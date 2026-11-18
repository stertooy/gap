/****************************************************************************
**
**  This file is part of GAP, a system for computational discrete algebra.
**
**  Copyright of GAP belongs to its developers, whose names are too numerous
**  to list here. Please refer to the COPYRIGHT file for details.
**
**  SPDX-License-Identifier: GPL-2.0-or-later
**
**  Objects Collected From The Left.
**  This file contains a collector from the left for polycyclic
**  presentations.
**  The recursive path follows V. Gebhardt, J. Symbolic Computation 34
**  (2002), 213-228, doi:10.1006/jsco.2002.0559.
**
**  Keeping this collector in the kernel lets users run the Polycyclic package
**  without compiling a separate kernel extension.
*/

#include "objcftl.h"

#include "ariths.h"
#include "bool.h"
#include "error.h"
#include "gapstate.h"
#include "gaputils.h"
#include "gvars.h"
#include "integer.h"
#include "modules.h"
#include "plist.h"


#ifdef HPCGAP
static ModuleStateOffset CFTLStateOffset = -1;

struct CFTLModuleState {
#endif
    DECL_MODULE_STATE Obj WORD_STACK;
    DECL_MODULE_STATE Obj WORD_EXPONENT_STACK;
    DECL_MODULE_STATE Obj SYLLABLE_STACK;
    DECL_MODULE_STATE Obj EXPONENT_STACK;
#ifdef HPCGAP
};

// for debugging from GDB / lldb, we mark this as extern inline
extern inline struct CFTLModuleState *CFTLState(void)
{
    return (struct CFTLModuleState *)StateSlotsAtOffset(CFTLStateOffset);
}

#define WORD_STACK  (CFTLState()->WORD_STACK)
#define WORD_EXPONENT_STACK  (CFTLState()->WORD_EXPONENT_STACK)
#define SYLLABLE_STACK  (CFTLState()->SYLLABLE_STACK)
#define EXPONENT_STACK  (CFTLState()->EXPONENT_STACK)
#endif

static inline Obj IncInt(Obj x)
{
    if (IS_INTOBJ(x) && x != INTOBJ_MAX) {
        return (Obj)((Int)x + (Int)4);
    }
    return SumInt(x, INTOBJ_INT(1));
}

static inline Obj DecInt(Obj x)
{
    if (IS_INTOBJ(x) && x != INTOBJ_MIN) {
        return (Obj)((Int)x - (Int)4);
    }
    return DiffInt(x, INTOBJ_INT(1));
}

static inline Obj FastAInvInt(Obj x)
{
    if (IS_INTOBJ(x) && x != INTOBJ_MIN)
        return INTOBJ_INT(-INT_INTOBJ(x));
    return AInvInt(x);
}

static inline Obj HalfExponent(Obj exponent)
{
    if (IS_INTOBJ(exponent))
        return INTOBJ_INT(INT_INTOBJ(exponent) / 2);
    return QuoInt(exponent, INTOBJ_INT(2));
}

#define IS_INT_ZERO( n )  ((n) == INTOBJ_INT(0))

#define GET_COMMUTE( g )  INT_INTOBJ(ELM_PLIST(commute,(g)))

#define GET_EXPONENT( g ) ( ((g) <= LEN_PLIST(exp)) ? \
                            ELM_PLIST( exp, (g) ) : (Obj)0 )
#define GET_IPOWER( g )   ( ((g) <= LEN_PLIST(ipow)) ? \
                            ELM_PLIST( ipow, (g) ) : (Obj)0 )

/* Recursive calls use only stack entries above their caller's top. */
#define PUSH_STACK(word, exponent) do { \
    if (LEN_PLIST(word) == 0) \
        break; \
    st++; \
    GROW_PLIST(wst, st); \
    GROW_PLIST(west, st); \
    GROW_PLIST(sst, st); \
    GROW_PLIST(est, st); \
    SET_ELM_PLIST(wst, st, word); \
    SET_ELM_PLIST(west, st, exponent); \
    SET_ELM_PLIST(sst, st, INTOBJ_INT(1)); \
    SET_ELM_PLIST(est, st, ELM_PLIST(word, 2)); \
} while (0)

/* Do not retain temporary words after their collection has finished. */
#define POP_STACK() do { \
    SET_ELM_PLIST_RAW(wst, st, 0); \
    SET_ELM_PLIST_RAW(west, st, 0); \
    SET_ELM_PLIST_RAW(est, st, 0); \
    st--; \
} while (0)

/* Delay squaring until its temporary words pay off on small collections. */
#define WORD_POWER_CUTOFF 256

static BOOL UseWordPower(Obj exponent)
{
    return !IS_INTOBJ(exponent) || INT_INTOBJ(exponent) > WORD_POWER_CUTOFF;
}

static void AddIn(Obj list, Obj w, Obj e)
{
    Int g, i;
    Obj r, s, t;

    for (i = 1; i < LEN_PLIST(w); i += 2) {
        g = INT_INTOBJ(ELM_PLIST(w, i));

        s = ELM_PLIST(w, i + 1);
        C_PROD_FIA(t, s, e);

        r = ELM_PLIST(list, g);
        C_SUM_FIA(s, t, r);

        SET_ELM_PLIST(list, g, s);
    }
}

/* Reduce a finite exponent and return the power relation to collect. */
static ALWAYS_INLINE Obj ReduceExponent(Obj pcp, Obj list, Int g, Obj *exponent)
{
    Obj orders = CONST_ADDR_OBJ(pcp)[PC_EXPONENTS];
    if (g > LEN_PLIST(orders) || ELM_PLIST(orders, g) == (Obj)0)
        return (Obj)0;

    Obj order = ELM_PLIST(orders, g);
    Obj value = ELM_PLIST(list, g);
    BOOL negative = IS_NEG_INT(value);
    if (!negative && LtInt(value, order))
        return (Obj)0;

    Obj remainder = ModInt(value, order);
    SET_ELM_PLIST(list, g, remainder);

    Obj powers = CONST_ADDR_OBJ(pcp)[negative ? PC_INVERSEPOWERS : PC_POWERS];
    Obj relation = g <= LEN_PLIST(powers) ? ELM_PLIST(powers, g) : (Obj)0;
    if (relation != (Obj)0) {
        *exponent = QuoInt(value, order);
        /* QuoInt truncates toward zero; the remainder here is nonnegative. */
        if (negative) {
            if (!IS_INT_ZERO(remainder))
                *exponent = DecInt(*exponent);
            *exponent = FastAInvInt(*exponent);
        }
    }
    return relation;
}

static void ReduceAbelianSuffix(Obj pcp, Obj list, Int first)
{
    Int last = LEN_PLIST(CONST_ADDR_OBJ(pcp)[PC_EXPONENTS]);
    for (Int h = first; h <= last; h++) {
        if (IS_INT_ZERO(ELM_PLIST(list, h)))
            continue;
        Obj power;
        Obj relation = ReduceExponent(pcp, list, h, &power);
        if (relation != (Obj)0)
            AddIn(list, relation, power);
    }
}

/* In an abelian suffix, accumulate powers and then reduce their carries. */
static void CollectAbelianWordPower(Obj pcp, Obj list, Obj word, Obj exponent)
{
    AddIn(list, word, exponent);
    ReduceAbelianSuffix(pcp, list, INT_INTOBJ(ELM_PLIST(word, 1)));
}

static void CollectPolycycInternal(Obj pcp, Obj list, Obj word, Int bottom);

static Obj NewExponentVector(Int ngens)
{
    Obj vector = NEW_PLIST(T_PLIST, ngens);
    SET_LEN_PLIST(vector, ngens);
    for (Int i = 1; i <= ngens; i++)
        SET_ELM_PLIST_RAW(vector, i, INTOBJ_INT(0));
    CHANGED_BAG(vector);
    return vector;
}

static Obj WordFromExponentVector(Obj vector, Int first, Int last)
{
    Int len = 0;
    for (Int i = first; i <= last; i++) {
        if (!IS_INT_ZERO(ELM_PLIST(vector, i)))
            len += 2;
    }

    Obj word = NEW_PLIST(T_PLIST, len);
    SET_LEN_PLIST(word, len);
    Int pos = 1;
    for (Int i = first; i <= last; i++) {
        Obj exponent = ELM_PLIST(vector, i);
        if (!IS_INT_ZERO(exponent)) {
            SET_ELM_PLIST_RAW(word, pos, INTOBJ_INT(i));
            SET_ELM_PLIST_RAW(word, pos + 1, exponent);
            pos += 2;
        }
    }
    CHANGED_BAG(word);
    return word;
}

static void CollectWordPowerInto(Obj pcp, Obj list, Obj word, Obj exponent,
                                 Int bottom)
{
    /* Gebhardt, Algorithm 4.1. */
    if (IS_INT_ZERO(exponent) || LEN_PLIST(word) == 0)
        return;
    if (!IS_POS_INT(exponent))
        ErrorQuit("internal word power exponent must be positive", 0, 0);

    Int first = INT_INTOBJ(ELM_PLIST(word, 1));
    Obj commute = CONST_ADDR_OBJ(pcp)[PC_COMMUTE];
    if (first == INT_INTOBJ(ELM_PLIST(commute, first))) {
        CollectAbelianWordPower(pcp, list, word, exponent);
        return;
    }

    if (!UseWordPower(exponent)) {
        Int count = INT_INTOBJ(exponent);
        for (Int i = 0; i < count; i++)
            CollectPolycycInternal(pcp, list, word, bottom);
        return;
    }

    Int ngens = INT_INTOBJ(CONST_ADDR_OBJ(pcp)[PC_NUMBER_OF_GENERATORS]);
    Obj base = NewExponentVector(ngens);
    CollectPolycycInternal(pcp, base, word, bottom);

    for (;;) {
        Obj baseWord = WordFromExponentVector(base, 1, ngens);
        if (LEN_PLIST(baseWord) == 0)
            return;
        if (IS_ODD_INT(exponent)) {
            CollectPolycycInternal(pcp, list, baseWord, bottom);
        }

        exponent = HalfExponent(exponent);
        if (IS_INT_ZERO(exponent))
            return;
        CollectPolycycInternal(pcp, base, baseWord, bottom);
    }
}

static Obj NormalFormPower(Obj pcp, Obj word, Obj exponent, Int bottom)
{
    Int ngens = INT_INTOBJ(CONST_ADDR_OBJ(pcp)[PC_NUMBER_OF_GENERATORS]);
    Obj vector = NewExponentVector(ngens);
    CollectWordPowerInto(pcp, vector, word, exponent, bottom);
    return WordFromExponentVector(vector, 1, ngens);
}

static Obj ConjugateEntry(Obj table, Int h, Int g)
{
    if (h > LEN_PLIST(table))
        return (Obj)0;
    Obj row = ELM_PLIST(table, h);
    if (row == (Obj)0 || g > LEN_PLIST(row))
        return (Obj)0;
    return ELM_PLIST(row, g);
}

static Obj ApplyAutomorphism(Obj pcp, Obj input, Obj images, Obj inverseImages,
                             Int last, Int bottom)
{
    Int ngens = INT_INTOBJ(CONST_ADDR_OBJ(pcp)[PC_NUMBER_OF_GENERATORS]);
    Obj gens = CONST_ADDR_OBJ(pcp)[PC_GENERATORS];
    Obj igens = CONST_ADDR_OBJ(pcp)[PC_INVERSES];
    if (LEN_PLIST(input) == 0)
        return input;
    if (LEN_PLIST(input) == 2) {
        Int h = INT_INTOBJ(ELM_PLIST(input, 1));
        Obj exponent = ELM_PLIST(input, 2);
        Obj orders = CONST_ADDR_OBJ(pcp)[PC_EXPONENTS];
        /* Reuse generator images; finite factors may still need reduction. */
        if (h > LEN_PLIST(orders) || ELM_PLIST(orders, h) == (Obj)0) {
            if (exponent == INTOBJ_INT(1))
                return h <= last ? ELM_PLIST(images, h) : ELM_PLIST(gens, h);
            if (exponent == INTOBJ_INT(-1))
                return h <= last ? ELM_PLIST(inverseImages, h)
                                 : ELM_PLIST(igens, h);
        }
    }
    Obj result = NewExponentVector(ngens);

    for (Int i = 1; i < LEN_PLIST(input); i += 2) {
        Int h = INT_INTOBJ(ELM_PLIST(input, i));
        Obj exponent = ELM_PLIST(input, i + 1);
        Obj word;
        if (IS_POS_INT(exponent)) {
            word = h <= last ? ELM_PLIST(images, h) : ELM_PLIST(gens, h);
        }
        else {
            word = h <= last ? ELM_PLIST(inverseImages, h)
                             : ELM_PLIST(igens, h);
            if (!word) {
                /* A supplied vector can contain a negative finite exponent.
                   Its normal form uses only the available images. */
                Obj normal = NormalFormPower(pcp, input, INTOBJ_INT(1), bottom);
                return ApplyAutomorphism(pcp, normal, images, inverseImages,
                                         last, bottom);
            }
            exponent = FastAInvInt(exponent);
        }
        CollectWordPowerInto(pcp, result, word, exponent, bottom);
    }
    return WordFromExponentVector(result, 1, ngens);
}

static BOOL IsGeneratorWord(Obj word, Int g, Int exponent)
{
    return LEN_PLIST(word) == 2 && ELM_PLIST(word, 1) == INTOBJ_INT(g) &&
           ELM_PLIST(word, 2) == INTOBJ_INT(exponent);
}

static Obj ConjugatePostfix(Obj pcp, Obj postfix, Int g, Obj exponent,
                            Int last, Int bottom)
{
    /* Gebhardt, Algorithm 4.6. */
    Obj gens = CONST_ADDR_OBJ(pcp)[PC_GENERATORS];
    Obj igens = CONST_ADDR_OBJ(pcp)[PC_INVERSES];
    Obj orders = CONST_ADDR_OBJ(pcp)[PC_EXPONENTS];
    Obj images = NEW_PLIST(T_PLIST, last);
    Obj inverseImages = NEW_PLIST(T_PLIST, last);
    SET_LEN_PLIST(images, last);
    SET_LEN_PLIST(inverseImages, last);

    Obj imageTable;
    Obj inverseImageTable;
    Obj power;
    if (IS_POS_INT(exponent)) {
        imageTable = CONST_ADDR_OBJ(pcp)[PC_CONJUGATES];
        inverseImageTable = CONST_ADDR_OBJ(pcp)[PC_INVERSECONJUGATES];
        power = exponent;
    }
    else {
        imageTable = CONST_ADDR_OBJ(pcp)[PC_CONJUGATESINVERSE];
        inverseImageTable =
            CONST_ADDR_OBJ(pcp)[PC_INVERSECONJUGATESINVERSE];
        power = FastAInvInt(exponent);
    }

    for (Int h = g + 1; h <= last; h++) {
        Obj word = ConjugateEntry(imageTable, h, g);
        SET_ELM_PLIST_RAW(images, h, word ? word : ELM_PLIST(gens, h));
        /* Gebhardt, Notation 4.4: inverses only for infinite-order factors. */
        if (h > LEN_PLIST(orders) || ELM_PLIST(orders, h) == (Obj)0) {
            Obj inverseWord = ConjugateEntry(inverseImageTable, h, g);
            SET_ELM_PLIST_RAW(inverseImages, h,
                              inverseWord ? inverseWord : ELM_PLIST(igens, h));
        }
    }

    CHANGED_BAG(images);
    CHANGED_BAG(inverseImages);

    /* Alternate the tables; their word entries remain read-only. */
    Obj squaredImages = NEW_PLIST(T_PLIST, last);
    Obj squaredInverseImages = NEW_PLIST(T_PLIST, last);
    SET_LEN_PLIST(squaredImages, last);
    SET_LEN_PLIST(squaredInverseImages, last);

    Obj result = postfix;
    for (;;) {
        if (IS_ODD_INT(power)) {
            result = ApplyAutomorphism(pcp, result, images, inverseImages,
                                       last, bottom);
        }

        power = HalfExponent(power);
        if (IS_INT_ZERO(power))
            break;
        BOOL isIdentity = 1;
        for (Int h = g + 1; h <= last; h++) {
            Obj image = ApplyAutomorphism(pcp, ELM_PLIST(images, h), images,
                                          inverseImages, last, bottom);
            SET_ELM_PLIST(squaredImages, h, image);
            isIdentity = isIdentity && IsGeneratorWord(image, h, 1);

            if (ELM_PLIST(inverseImages, h) != (Obj)0) {
                image = ApplyAutomorphism(pcp, ELM_PLIST(inverseImages, h),
                                          images, inverseImages, last, bottom);
                SET_ELM_PLIST(squaredInverseImages, h, image);
                /* Inverse tables may disagree during confluence checks. */
                isIdentity = isIdentity && IsGeneratorWord(image, h, -1);
            }
        }
        if (isIdentity)
            break;
        SWAP(Obj, images, squaredImages);
        SWAP(Obj, inverseImages, squaredInverseImages);
    }
    return result;
}

static BOOL UseHigherConjugates(Obj exponent, Int width)
{
    if (!IS_INTOBJ(exponent))
        return 1;
    Int cutoff = 8 * (width + 1);
    Int value = INT_INTOBJ(exponent);
    return value >= cutoff || value <= -cutoff;
}

/* Keep repeated-squaring temporaries out of the ordinary collection loop. */
static NOINLINE void CollectLargeGeneratorPower(Obj pcp, Obj list, Int g,
                                               Obj exponent, Int last,
                                               Int bottom)
{
    /* Gebhardt, Algorithm 4.10. */
    Obj combined;
    C_SUM_FIA(combined, ELM_PLIST(list, g), exponent);

    SET_ELM_PLIST(list, g, combined);
    Obj relationExponent;
    Obj relation = ReduceExponent(pcp, list, g, &relationExponent);

    /* Above PC_COMMUTE[g] the suffix commutes with every generator from g on. */
    Int first = g + 1;
    while (first <= last && IS_INT_ZERO(ELM_PLIST(list, first)))
        first++;
    if (first > last && !relation)
        return;
    ReduceAbelianSuffix(pcp, list, last + 1);
    Obj image = 0;
    if (first <= last) {
        Obj postfix = WordFromExponentVector(list, first, last);
        image = ConjugatePostfix(pcp, postfix, g, exponent, last, bottom);
        for (Int h = first; h <= last; h++)
            SET_ELM_PLIST(list, h, INTOBJ_INT(0));
    }

    /* The power carry precedes the conjugated suffix. */
    if (relation != (Obj)0)
        CollectWordPowerInto(pcp, list, relation, relationExponent, bottom);

    if (image)
        CollectPolycycInternal(pcp, list, image, bottom);
}

static void CollectPolycycInternal(Obj pcp, Obj list, Obj word, Int bottom)
{
    Int ngens =
        INT_INTOBJ(CONST_ADDR_OBJ(pcp)[PC_NUMBER_OF_GENERATORS]);
    Obj commute = CONST_ADDR_OBJ(pcp)[PC_COMMUTE];

    Obj gens = CONST_ADDR_OBJ(pcp)[PC_GENERATORS];
    Obj igens = CONST_ADDR_OBJ(pcp)[PC_INVERSES];

    Obj ipow = CONST_ADDR_OBJ(pcp)[PC_INVERSEPOWERS];
    Obj exp = CONST_ADDR_OBJ(pcp)[PC_EXPONENTS];

    Obj wst = WORD_STACK;
    Obj west = WORD_EXPONENT_STACK;
    Obj sst = SYLLABLE_STACK;
    Obj est = EXPONENT_STACK;

    Obj conj = 0, iconj = 0;
    Int st = bottom;
    Int g, syl, last;
    Obj e, ge, mge, we, s;
    Obj w, x, y;

    PUSH_STACK(word, INTOBJ_INT(1));

    while (st > bottom) {
        w = ELM_PLIST(wst, st);
        syl = INT_INTOBJ(ELM_PLIST(sst, st));
        e = ELM_PLIST(est, st);
        if (IS_INT_ZERO(e))
            goto unwind_stack;
        g = INT_INTOBJ(ELM_PLIST(w, syl));
        last = GET_COMMUTE(g);

        if (st > bottom + 1 && syl == 1) {
            we = ELM_PLIST(west, st);
            if (g == last) {
                CollectAbelianWordPower(pcp, list, w, we);
                POP_STACK();
                goto unwind_stack;
            }
            if (UseWordPower(we)) {
                w = NormalFormPower(pcp, w, we, st);
                POP_STACK();
                PUSH_STACK(w, INTOBJ_INT(1));
                goto unwind_stack;
            }
        }

        if ((s = GET_EXPONENT(g)) != (Obj)0 && IS_NEG_INT(e) &&
            g != last) {
            /* Finite factors have no inverse-conjugation tables. Rewrite
               g^e = g^r (g^-m)^q, with 0 <= r < m; see
               https://github.com/gap-packages/polycyclic/pull/197. */
            mge = ModInt(e, s);
            ge = QuoInt(e, s);
            if (!IS_INT_ZERO(mge))
                ge = DecInt(ge);
            ge = FastAInvInt(ge);
            SET_ELM_PLIST(est, st, INTOBJ_INT(0));
            y = GET_IPOWER(g);
            if (y != (Obj)0)
                PUSH_STACK(y, ge);
            if (!IS_INT_ZERO(mge)) {
                PUSH_STACK(ELM_PLIST(gens, g), INTOBJ_INT(1));
                SET_ELM_PLIST(est, st, mge);
            }
            goto unwind_stack;
        }

        if (g != last && UseHigherConjugates(e, ngens - g)) {
            SET_ELM_PLIST(est, st, INTOBJ_INT(0));
            CollectLargeGeneratorPower(pcp, list, g, e, last, st);
        }
        else {
            if (g == last) {
                s = ELM_PLIST(list, g);
                C_SUM_FIA(ge, s, e);
                SET_ELM_PLIST(est, st, INTOBJ_INT(0));
            }
            else if (IS_POS_INT(e)) {
                SET_ELM_PLIST(est, st, DecInt(e));
                conj = CONST_ADDR_OBJ(pcp)[PC_CONJUGATES];
                iconj = CONST_ADDR_OBJ(pcp)[PC_INVERSECONJUGATES];
                ge = IncInt(ELM_PLIST(list, g));
            }
            else {
                SET_ELM_PLIST(est, st, IncInt(e));
                conj = CONST_ADDR_OBJ(pcp)[PC_CONJUGATESINVERSE];
                iconj = CONST_ADDR_OBJ(pcp)[PC_INVERSECONJUGATESINVERSE];
                ge = DecInt(ELM_PLIST(list, g));
            }
            SET_ELM_PLIST(list, g, ge);

            y = ReduceExponent(pcp, list, g, &ge);

            Int first = g + 1;
            if (!y) {
                Int h;
                for (h = first; h <= last; h++) {
                    e = ELM_PLIST(list, h);
                    if (!IS_INT_ZERO(e) &&
                        ConjugateEntry(IS_POS_INT(e) ? conj : iconj, h, g))
                        break;
                }
                if (h > last)
                    goto unwind_stack;
                /* Fixed syllables can stay in place if none need reduction. */
                if (g >= LEN_PLIST(exp))
                    first = h;
            }
            for (Int h = last; h >= first; h--) {
                e = ELM_PLIST(list, h);
                if (IS_INT_ZERO(e))
                    continue;
                SET_ELM_PLIST(list, h, INTOBJ_INT(0));
                x = ConjugateEntry(IS_POS_INT(e) ? conj : iconj, h, g);
                if (x == (Obj)0)
                    x = IS_POS_INT(e) ? ELM_PLIST(gens, h)
                                      : ELM_PLIST(igens, h);
                if (IS_NEG_INT(e))
                    e = FastAInvInt(e);
                PUSH_STACK(x, e);
            }

            if (y != (Obj)0)
                PUSH_STACK(y, ge);
        }

      unwind_stack:
        while (st > bottom && IS_INT_ZERO(ELM_PLIST(est, st))) {
            w = ELM_PLIST(wst, st);
            syl = INT_INTOBJ(ELM_PLIST(sst, st));
            syl += 2;
            if (syl > LEN_PLIST(w)) {
                we = ELM_PLIST(west, st);
                if (we == INTOBJ_INT(1)) {
                    POP_STACK();
                }
                else {
                    SET_ELM_PLIST(west, st, DecInt(we));
                    SET_ELM_PLIST(sst, st, INTOBJ_INT(1));
                    SET_ELM_PLIST(est, st, ELM_PLIST(w, 2));
                }
            }
            else {
                SET_ELM_PLIST(sst, st, INTOBJ_INT(syl));
                SET_ELM_PLIST(est, st, ELM_PLIST(w, syl + 1));
            }
        }
    }
}

static Obj FuncCollectPolycyclic(Obj self, Obj pcp, Obj list, Obj word)
{
    Int ngens =
        INT_INTOBJ(CONST_ADDR_OBJ(pcp)[PC_NUMBER_OF_GENERATORS]);
    if (LEN_PLIST(word) == 0)
        return (Obj)0;
    if (LEN_PLIST(list) < ngens)
        ErrorQuit("vector too short", 0, 0);
    if (LEN_PLIST(word) % 2 != 0)
        ErrorQuit("Length of word odd", 0, 0);

    CollectPolycycInternal(pcp, list, word, 0);
    return (Obj)0;
}

/****************************************************************************
**
*F * * * * * * * * * * * * * initialize module * * * * * * * * * * * * * * *
*/


/****************************************************************************
**
*V  GVarFuncs . . . . . . . . . . . . . . . . . . list of functions to export
*/
static StructGVarFunc GVarFuncs[] = {
    GVAR_FUNC_3ARGS(CollectPolycyclic, pcp, list, word),
    { 0, 0, 0, 0, 0 }
};


/****************************************************************************
**
*F  InitKernel( <module> )  . . . . . . . . initialise kernel data structures
*/
static Int InitKernel(StructInitInfo * module)
{
    InitHdlrFuncsFromTable(GVarFuncs);
    return 0;
}


/****************************************************************************
**
*F  InitLibrary( <module> ) . . . . . . .  initialise library data structures
*/
static Int InitLibrary(StructInitInfo * module)
{
    ExportAsConstantGVar(PC_NUMBER_OF_GENERATORS);
    ExportAsConstantGVar(PC_GENERATORS);
    ExportAsConstantGVar(PC_INVERSES);
    ExportAsConstantGVar(PC_COMMUTE);
    ExportAsConstantGVar(PC_POWERS);
    ExportAsConstantGVar(PC_INVERSEPOWERS);
    ExportAsConstantGVar(PC_EXPONENTS);
    ExportAsConstantGVar(PC_CONJUGATES);
    ExportAsConstantGVar(PC_INVERSECONJUGATES);
    ExportAsConstantGVar(PC_CONJUGATESINVERSE);
    ExportAsConstantGVar(PC_INVERSECONJUGATESINVERSE);
    ExportAsConstantGVar(PC_DEEP_THOUGHT_POLS);
    ExportAsConstantGVar(PC_DEEP_THOUGHT_BOUND);
    ExportAsConstantGVar(PC_ORDERS);
    ExportAsConstantGVar(PC_DEFAULT_TYPE);

    InitGVarFuncsFromTable(GVarFuncs);
    return 0;
}

static Int InitModuleState(void)
{
    InitGlobalBag(&WORD_STACK, "WORD_STACK");
    InitGlobalBag(&WORD_EXPONENT_STACK, "WORD_EXPONENT_STACK");
    InitGlobalBag(&SYLLABLE_STACK, "SYLLABLE_STACK");
    InitGlobalBag(&EXPONENT_STACK, "EXPONENT_STACK");

    WORD_STACK = NEW_PLIST(T_PLIST, 4096);
    WORD_EXPONENT_STACK = NEW_PLIST(T_PLIST, 4096);
    SYLLABLE_STACK = NEW_PLIST(T_PLIST, 4096);
    EXPONENT_STACK = NEW_PLIST(T_PLIST, 4096);

    return 0;
}

/****************************************************************************
**
*F  InitInfoPcc() . . . . . . . . . . . . . . . . . . table of init functions
*/
static StructInitInfo module = {
    .type = MODULE_BUILTIN,
    .name = "objcftl",
    .initKernel = InitKernel,
    .initLibrary = InitLibrary,

#ifdef HPCGAP
    .moduleStateSize = sizeof(struct CFTLModuleState),
    .moduleStateOffsetPtr = &CFTLStateOffset,
#endif
    .initModuleState = InitModuleState,
};

StructInitInfo * InitInfoPcc(void)
{
    return &module;
}
