import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.WidthScale
/-! # The prescribed width on the zero section

The promoted logarithmic remainder appends a zero coefficient for
the physical transverse variable. Together with the same scale
monomial, this reads the lower realization's exact width at every
admitted zero-section input. Source: `05-elimination.tex:103–117,
233–252,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (h : SectionOf I J)

/-- The constant affine logarithmic unit with the extra zero
coefficient has the same value at the zero section. -/
theorem affine_log_unit (c : ℝ) (v : Space J.n) (x : Space (J.n+J.k)) :
    I.history.value (.logUnit c (Fin.snoc v 0 ∘ Fin.cast h.1)) (I.inputAt J h.2.2.2.1 x) =
      J.history.value (.logUnit c v) x := by
  let tailCoeff : Space (J.n+1) := Fin.snoc v 0
  have sum : (∑ i : Fin I.n, (tailCoeff ∘ Fin.cast h.1) i *
      I.inputAt J h.2.2.2.1 x (Fin.castAdd I.k i)) = ∑ i : Fin J.n, v i * x (Fin.castAdd J.k i) := by
    calc
      _ = ∑ j : Fin (J.n+1), tailCoeff j * I.inputAt J h.2.2.2.1 x (Fin.castAdd I.k (Fin.cast h.1.symm j)) := by
        refine Fintype.sum_equiv (finCongr h.1) _ _ fun j => ?_
        simp [Function.comp_def]
      _ = _ := by
        unfold tailCoeff
        rw [Fin.sum_univ_castSucc,Fin.snoc_last,zero_mul,add_zero]
        apply Finset.sum_congr rfl
        intro j _
        obtain ⟨_,_,_,lower,_⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
        have eq := lower x (Fin.castAdd I.k (Fin.cast h.1.symm j.castSucc)) (Fin.castAdd J.k j) (.inl ⟨j.isLt,rfl⟩)
        rw [Fin.snoc_castSucc,eq]
  simp only [StageHistory.value,PacketFormula.value,FloorPlan.logUnit_value,← sum,tailCoeff]

/-- With the same monomial and its zero-padded affine remainder,
the prescribed physical width restricts exactly to the lower width. -/
theorem width_on_section (u : StageWidth I) (v : StageWidth J) (same : J.m = I.m)
    (exponent : u.exponent = v.exponent ∘ Fin.cast same.symm)
    (c : ℝ) (coeff : Space J.n)
    (ambientUnit : u.unit = .logUnit c (Fin.snoc coeff 0 ∘ Fin.cast h.1))
    (lowerUnit : v.unit = .logUnit c coeff) :
    ∀ x ∈ J.field.core.realDomain, u.current I (I.inputAt J h.2.2.2.1 x) = v.current J x := by
  intro x hx
  rw [Width.current_product,Width.current_product,ambientUnit,lowerUnit,h.affine_log_unit]
  simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
  change _ * monomialValue I.field u.exponent (I.inputAt J h.2.2.2.1 x) =
    _ * monomialValue J.field v.exponent x
  rw [exponent,h.2.2.2.1.read_monomial same _ x hx]

#print axioms affine_log_unit
#print axioms width_on_section

end Hilbert16.CleanRoom.SectionOf
