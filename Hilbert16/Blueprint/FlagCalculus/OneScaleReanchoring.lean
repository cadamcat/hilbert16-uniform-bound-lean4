import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
/-! # Reanchoring one-scale source paths without changing their contours -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Reanchoring preserves every actual free and background function. -/
def FreePath.reanchor {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (anchor : ℝ) (hanchor : P.start < anchor) : FreePath F :=
  { P with anchor := anchor, anchor_after_start := hanchor }

end Hilbert16.Blueprint
