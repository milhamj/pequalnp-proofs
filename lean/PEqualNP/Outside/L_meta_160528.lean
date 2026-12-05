import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160528_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_160528_aux

theorem PEqualNP.Outside.L_meta_160528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576188073419735039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_160528_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160528_aux.witness],
    by decide,
    by decide +kernel⟩
