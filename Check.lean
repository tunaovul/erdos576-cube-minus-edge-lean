import Erdos576CubeMinusEdge

/-! Checks that `Erdos576CubeMinusEdge.proof` proves `Erdos576CubeMinusEdge.statement` and prints
the axioms the proof depends on. -/

theorem check : Erdos576CubeMinusEdge.statement := Erdos576CubeMinusEdge.proof

#print axioms check
