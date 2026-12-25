import SolvedConjectures

/-! Run `lake env lean Audit.lean` to print the statements and the axioms they use. -/

#check @SpiderL5.zero_rotatable
#check @SpiderGeneral.zero_rotatable
#print axioms SpiderL5.zero_rotatable
#print axioms SpiderGeneral.zero_rotatable

-- Result 3: the proofs match the statements in `HyperbolicPolygons/Statement.lean`.
example : HyperbolicPolygons.LowerBoundStatement := fun n _ P h => HyperbolicPolygons.lower_bound n P h
example : HyperbolicPolygons.ConstructionStatement := fun n _ h => HyperbolicPolygons.construction n h
example : HyperbolicPolygons.MainStatement := fun n _ h => HyperbolicPolygons.main n h
#check @HyperbolicPolygons.main
#print axioms HyperbolicPolygons.main

-- Result 5: the proof matches the statement in `GraphExcedances/Statement.lean`.
example : GraphExcedance.MainStatement := GraphExcedance.main
#check @GraphExcedance.blocksComplete_of_orderIndependent
#print axioms GraphExcedance.main

-- Result 6: the proofs match the statements in `SymmetricTrees/Statement.lean`.
example : SymmetricTrees.FourLevelStatement := SymmetricTrees.fourLevel
example : SymmetricTrees.BroomVertexStatement := SymmetricTrees.broomVertex
example : SymmetricTrees.BroomStatement := SymmetricTrees.broom
#print axioms SymmetricTrees.fourLevel
#print axioms SymmetricTrees.broomVertex
#print axioms SymmetricTrees.broom
#print axioms SymmetricTrees.tree_isTree

-- Result 7: the theorem of Bermond, Favaron and Maheo is an explicit hypothesis, not proved here.
#print HajosCirculant.BermondFavaronMaheoCyclic
#print HajosCirculant.CycleDecomposition
#check @HajosCirculant.hajos_circulant
#print axioms HajosCirculant.hajos_circulant

-- Result 8: definitions, main theorem and the two refuted conjectures.
#print BipartiteLabeling.IsRhoLabeling
#print BipartiteLabeling.IsOddGraceful
#print BipartiteLabeling.IsGraceful
#check @BipartiteLabeling.exists_connected_bipartite
#check @BipartiteLabeling.not_all_bipartite_rho
#check @BipartiteLabeling.not_all_bipartite_oddGraceful
#print axioms BipartiteLabeling.exists_connected_bipartite
#print axioms BipartiteLabeling.not_all_bipartite_rho
#print axioms BipartiteLabeling.not_all_bipartite_oddGraceful
