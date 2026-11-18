gap> START_TEST("collector-recursive.tst");
#@if LoadPackage("polycyclic", false) <> fail

# Evaluate words in matrices or permutations, independently of the collector.
gap> collectorValue := function(gens, ev, word)
>     local value, i;
>     value := Product([1..Length(gens)], i -> gens[i]^ev[i]);
>     for i in [1,3..Length(word)-1] do
>         value := value * gens[word[i]]^word[i+1];
>     od;
>     return value;
> end;;
gap> collectorCheck := function(coll, gens, initial, word)
>     local ev, orders, expected, fixedword;
>     ev := ShallowCopy(initial);
>     expected := collectorValue(gens, initial, word);
>     fixedword := Immutable(word);
>     CollectPolycyclic(coll, ev, fixedword);
>     orders := RelativeOrders(coll);
>     return fixedword = word and ForAll([1..Length(ev)], i -> orders[i] = 0
>         or (0 <= ev[i] and ev[i] < orders[i]))
>         and collectorValue(gens, ev, []) = expected;
> end;;

# Negative finite exponents and zeros: gap-packages/polycyclic#197.
# https://github.com/gap-packages/polycyclic/pull/197
gap> G := UnitriangularPcpGroup(4, 2);;
gap> coll := Collector(G);;
gap> ev := [0,0,0,0,1,0];;
gap> CollectPolycyclic(coll, ev, [1,0]); ev;
[ 0, 0, 0, 0, 1, 0 ]
gap> collectorCheck(coll, G!.mats, ev, [1,-1]);
true
gap> ForAll(Tuples([1..6], 2), g -> ForAll(Tuples([-3..3], 2), e ->
>     collectorCheck(coll, G!.mats, [1,0,1,1,0,1],
>         [g[1],e[1],1,0,g[2],e[2]])));
true

# The D16 presentation from PR #197 has a power relation skipping generator 2.
gap> coll := FromTheLeftCollector(4);;
gap> for i in [1..4] do SetRelativeOrder(coll, i, 2); od;
gap> SetPower(coll, 1, [3,1]); SetPower(coll, 3, [4,1]);
gap> SetConjugate(coll, 2, 1, [2,1,3,1]);
gap> SetConjugate(coll, 3, 2, [3,1,4,1]);
gap> UpdatePolycyclicCollector(coll);
gap> a := (1,2,3,4,5,6,7,8);; b := (2,8)(3,7)(4,6);;
gap> gens := [a,b,a^2,a^4];;
gap> ev := [0,0,0,0];;
gap> CollectPolycyclic(coll, ev, [1,2,2,-1]); ev;
[ 0, 1, 1, 1 ]
gap> big := 2^80+1;;
gap> powers := [-big,-257,-256,-255,-65,-9,-8,-3,-2,-1,0,
>     1,2,3,8,9,65,255,256,257,big];;
gap> ForAll(Tuples([0,1], 4), v -> ForAll([1..4], g ->
>     ForAll(powers, e -> collectorCheck(coll, gens, v, [g,e]))));
true

# Conjugation also accepts a negative finite exponent in the accumulator.
gap> collectorCheck(coll, gens, [0,-1,-1,1], [1,65]);
true

# Noncentral power tails of infinite order, again skipping generator 2.
gap> coll := FromTheLeftCollector(4);;
gap> SetRelativeOrder(coll, 1, 2); SetPower(coll, 1, [3,1]);
gap> SetConjugate(coll, 2, 1, [2,1,4,1]);
gap> SetConjugate(coll, 3, 2, [3,1,4,-2]);
gap> UpdatePolycyclicCollector(coll);
gap> gens := List([1..4], i -> IdentityMat(3));;
gap> gens[1][1][2] := 1;; gens[2][2][3] := 1;;
gap> gens[3][1][2] := 2;; gens[4][1][3] := -1;;
gap> gens[1]^2 = gens[3] and gens[2]^gens[1] = gens[2]*gens[4]
>     and gens[3]^gens[2] = gens[3]*gens[4]^-2;
true
gap> ForAll(powers, e -> collectorCheck(coll, gens, [1,257,-256,2],
>     [1,e,2,-257,1,-e,3,e]));
true

# Conjugation adds 7*e to the third exponent and carries multiples of 5.
gap> coll := FromTheLeftCollector(4);;
gap> SetConjugate(coll, 2, 1, [2,1,3,1]);
gap> SetRelativeOrder(coll, 3, 5); SetPower(coll, 3, [4,1]);
gap> UpdatePolycyclicCollector(coll);
gap> for e in [1000,-1000] do
>     ev := [0,7,4,3];
>     CollectPolycyclic(coll, ev, [1,e]); Print(ev, "\n");
> od;
[ 1000, 7, 4, 1403 ]
[ -1000, 7, 4, -1397 ]

# Unreduced finite entries on either side of a moved generator.
gap> coll := FromTheLeftCollector(5);;
gap> SetRelativeOrder(coll, 2, 5); SetRelativeOrder(coll, 5, 5);
gap> SetConjugate(coll, 3, 1, [3,1,4,1]); UpdatePolycyclicCollector(coll);
gap> ev := [0,-1,1,0,0];; CollectWordOrFail(coll, ev, [1,1]);; ev;
[ 1, 4, 1, 1, 0 ]
gap> ev := [0,0,1,0,6];; CollectWordOrFail(coll, ev, [1,64]);; ev;
[ 64, 0, 1, 64, 1 ]

# Relative order one leaves only the power tail, even for negative exponents.
gap> coll := FromTheLeftCollector(4);;
gap> SetRelativeOrder(coll, 1, 1); SetPower(coll, 1, [3,1]);
gap> SetConjugate(coll, 2, 1, [2,1,4,1]);
gap> SetConjugate(coll, 3, 2, [3,1,4,-1]);
gap> UpdatePolycyclicCollector(coll);
gap> gens[3][1][2] := 1;;
gap> ForAll(powers, e -> collectorCheck(coll, gens, [0,257,-256,2],
>     [1,e,2,-257,1,-e,3,e]));
true

# Abelian word powers propagate finite carries into infinite generators.
gap> checks := [];;
gap> for m in [5,1021] do
>     coll := FromTheLeftCollector(3);
>     SetRelativeOrder(coll, 2, m); SetPower(coll, 2, [3,1]);
>     SetConjugate(coll, 2, 1, [2,m-1,3,-1]);
>     SetConjugate(coll, 3, 1, [3,-1]);
>     UpdatePolycyclicCollector(coll);
>     gens := List([1..3], i -> IdentityMat(4));
>     gens[1][1][1] := -1; gens[1][3][4] := 1;
>     gens[2][1][2] := 1; gens[3][1][2] := m;
>     Add(checks, ForAll([-big,-257,-256,-255,255,256,257,big], e ->
>         collectorCheck(coll, gens, [17,m-1,big], [1,e,2,257,3,-e])));
> od;
gap> checks;
[ true, true ]

# Exercise repeated squaring on both sides of the hybrid cutoffs.
gap> G := UnitriangularPcpGroup(4, 0);;
gap> coll := Collector(G);;
gap> powers := [-257,-256,-255,-65,-64,-63,-49,-48,-47,-2,-1,0,
>     1,2,47,48,49,63,64,65,255,256,257];;
gap> ForAll(powers, e -> collectorCheck(coll, G!.mats,
>     [17,-257,256,-13,257,big], [6,e,3,-e,2,e+1,1,e,4,0,2,-e]));
true
gap> ForAll([-big,big], e -> ForAll([-big,big], f ->
>     collectorCheck(coll, G!.mats, [0,e,f,0,e,0],
>         [3,e,1,f,2,e+1])));
true

# A fixed central suffix survives the shortcut for an empty moved part.
gap> ForAll([-big,big], e -> collectorCheck(coll, G!.mats,
>     [17,0,0,0,0,big], [1,e]));
true

# A commuting first syllable must not disable recursion for later syllables.
gap> collectorCheck(coll, G!.mats, [0,big,0,0,0,0], [6,1,1,1]);
true

# Crossing the immediate-integer bounds must use GAP's integer arithmetic.
gap> smallmin := -2^(8*GAPInfo.BytesPerVariable-4);;
gap> ForAll([smallmin,-smallmin-1], e ->
>     collectorCheck(coll, G!.mats, [e,257,-1,0,0,0], [1,SignInt(e)]));
true
gap> collectorCheck(coll, G!.mats, [0,smallmin,0,0,0,0], [1,1]);
true
gap> ev := [1,-2,3,-4,5,-6];;
gap> CollectPolycyclic(coll, ev, []); CollectPolycyclic(coll, ev, [1,0,6,0]);
gap> ev;
[ 1, -2, 3, -4, 5, -6 ]

# Reuse the collector after full garbage collections and large allocations.
gap> checks := [];;
gap> for i in [1..5] do
>     GASMAN("collect");
>     Add(checks, collectorCheck(coll, G!.mats, [0,big,-big,0,big,0],
>         [3,big+i,1,-big-i,2,big+1]));
> od;
gap> checks;
[ true, true, true, true, true ]

# Identity detection must check inverse images before consistency is known.
gap> coll := FromTheLeftCollector(3);;
gap> UpdatePolycyclicCollector(coll);
gap> coll![PC_COMMUTE] := [2,2,3];;
gap> coll![PC_INVERSECONJUGATES] := [,[[2,-1,3,1]]];;
gap> ev := [0,-1,0];;
gap> CollectPolycyclic(coll, ev, [1,64]); ev;
[ 64, -1, 64 ]

# An inconsistent presentation can have an empty conjugate relation.
gap> coll := FromTheLeftCollector(2);;
gap> SetRelativeOrder(coll, 1, 2); SetConjugate(coll, -2, 1, []);
gap> UpdatePolycyclicCollector(coll);
gap> ev := [0,-1];; CollectWordOrFail(coll, ev, [1,1]);; ev;
[ 1, 0 ]

#@fi
gap> STOP_TEST("collector-recursive.tst");
