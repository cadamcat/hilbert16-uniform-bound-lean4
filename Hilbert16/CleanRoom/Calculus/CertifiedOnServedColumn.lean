import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ServedCertifiedWindow
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Exact certified inputs on the column of a served strip -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}

/-- The selected point may be on the real ray of the trial's column.
The ordinary match and the room comparisons at the selected point and
its preceding side give all the exact certification clauses.
Source: `03-separation.tex:91–112,1144–1209`; `04-calculus.tex:695–817`. -/
theorem WindowFrameServing.certifiedPoint_onColumn {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power R X) (i : ι) (E : PacketEvaluation C (S.actual.test i))
    {lift : Bool → Fin m → Tag} (lifts : E.lift = lift) {sign : Bool} {j : Fin m} {z : ℂ}
    (column : z.re = (X.point i).re) (inRoom : z ∈ ((A.test i).geometry.room sign j).domain)
    (primary : X.tests.value i z = (A.test i).ordinary.value z)
    (error : (S.actual.test i).geometry.error.value (X.point i).re ≤ 1 / 10)
    (wider : ∀ (w : ℂ), w.re = (X.point i).re → ∀ sign j,
      w ∈ ((A.test i).geometry.room sign j).domain → w ∈ ((S.actual.test i).geometry.room sign j).domain)
    (second : ∀ hj : 0 < j.val,
      ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
        let w := sidePointBefore (A.test i) sign j hj z
        X.tests.value i w = (A.test i).ordinary.value w) :
    CertifiedPointClauses (A.test i) lift (S.actual.test i) E sign j z := by
  refine ⟨S.input_eq_of_ordinaryMatch i primary, lifts, fun l => column.symm ▸ S.rate_eq i l,
    fun l => column.symm ▸ S.logarithm_eq i l, wider z column sign j inRoom, column.symm ▸ error, ?_⟩
  intro hj above
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  let Q := (A.test i).geometry.room sign prev
  let w := sidePointBefore (A.test i) sign j hj z
  have re : w.re = z.re := by simp [w, sidePointBefore, atHeight]
  have height : signedHeight sign w = Q.side z.re := signedHeight_atHeight _ _ _
  have start : Q.start < z.re := by
    change ((A.test i).geometry.room sign prev).start < _
    rw [(A.test i).geometry.common_start, ← (A.test i).geometry.common_start sign j]
    exact inRoom.1
  obtain ⟨lowerGood, goodSide, sideUpper⟩ := Q.ordered _ start
  have collar := Q.collar_positive _ start
  have width := Q.side_positive _ start
  have lower : Q.lower z.re < Q.side z.re := by linarith
  have upper : Q.side z.re < Q.upper z.re := by linarith
  have sideRoom : w ∈ Q.domain := ⟨by rwa [re], by rwa [re, height], by rwa [re, height]⟩
  have servedSide := wider w (re.trans column) sign prev sideRoom
  have bound := servedSide.2.1
  rw [height, re] at bound
  exact ⟨bound, S.input_eq_of_ordinaryMatch i (second hj above)⟩

#print axioms WindowFrameServing.certifiedPoint_onColumn

end Hilbert16.CleanRoom
