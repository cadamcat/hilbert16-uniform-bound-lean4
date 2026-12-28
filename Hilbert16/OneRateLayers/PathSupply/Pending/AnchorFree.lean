import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Put `P := X.path q`, `a := P.anchor`, `Q := X.subsequence q`,
`L := T.logarithm Q (F.freeNode l)`. `P.start < a` (`P.anchor_after_start`), so
`P.freeLog a l = (P.referenceLog (F.freeNode l) a : ℂ)` (`P.free_agreement`, `P.freeLog_real`,
`Complex.ext`). `X.through_anchor q (F.freeNode l)`, `T.flag_scale Q _`: the reference log is
`Real.log (Real.exp L.value.re) = L.value.re`; `T.logarithm_real` gives `L.value = (L.value.re : ℂ)`.
Then `(Cr.flag_identity true T.firstBand (T.lift Q) _ (T.logarithm Q) (T.background Q)).1 l`
gives `Complex.exp L.value = (T.point Q (Fin.natAdd n l) : ℂ)`. -/
/-- At the anchor of an explicit path through the scales of targets, the exponentials of the
free logarithms are the free coordinates of the target point. -/
theorem targets_anchor_free {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b} (T : PacketTargets Cr W) {B : ℝ}
    (X : ExplicitFlagPaths T.flag B) (q : ℕ) (l : Fin k) :
    Complex.exp ((X.path q).freeLog ((X.path q).anchor) l) =
      (T.point (X.subsequence q) (Fin.natAdd n l) : ℂ) := by
  let P := X.path q
  let Q := X.subsequence q
  have hreal : (P.freeLog (P.anchor : ℂ) l).re =
      (T.logarithm Q (F.freeNode l)).value.re := by
    rw [← P.free_agreement l P.anchor P.anchor_after_start]
    rw [X.through_anchor q (F.freeNode l), T.flag_scale]
    exact Real.log_exp _
  have him : (P.freeLog (P.anchor : ℂ) l).im =
      (T.logarithm Q (F.freeNode l)).value.im := by
    rw [P.freeLog_real P.anchor P.anchor_after_start l,
      T.logarithm_real Q (F.freeNode l)]
  have hvalue : P.freeLog (P.anchor : ℂ) l =
      (T.logarithm Q (F.freeNode l)).value := by
    exact Complex.ext hreal him
  have hflag := (Cr.flag_identity true T.firstBand (T.lift Q)
    (fun j => (T.point Q j : ℂ)) (T.logarithm Q) (T.background Q)).1 l
  rw [hvalue]
  exact hflag

end Hilbert16.OneRateLayers.PathSupply
