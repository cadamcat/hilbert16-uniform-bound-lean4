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
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.PromotionSectionWidth
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The restriction of a physically calibrated width

The full ambient affine remainder may contain the transverse
coordinate. Its zero-section restriction drops that coefficient;
the retained coefficients and the strict scale exponent are the
same. The resulting lower unit is regular with no negative
monomial divisors. Source: `05-elimination.tex:120–135,233–252,
838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (h : SectionOf I J)

/-- The affine remainder restricts by deleting its last ordinary
coefficient, irrespective of the coefficient's original value. -/
theorem full_affine_log_unit (c : ℝ) (v : Space I.n) (x : Space (J.n+J.k)) :
    I.history.value (.logUnit c v) (I.inputAt J h.2.2.2.1 x) =
      J.history.value (.logUnit c (fun j => v (Fin.cast h.1.symm j.castSucc))) x := by
  have sum : (∑ i : Fin I.n, v i * I.inputAt J h.2.2.2.1 x (Fin.castAdd I.k i)) =
      ∑ i : Fin J.n, v (Fin.cast h.1.symm i.castSucc) * x (Fin.castAdd J.k i) := by
    calc
      _ = ∑ j : Fin (J.n+1), v (Fin.cast h.1.symm j) * I.inputAt J h.2.2.2.1 x (Fin.castAdd I.k (Fin.cast h.1.symm j)) := by
        refine Fintype.sum_equiv (finCongr h.1) _ _ fun j => ?_
        simp
      _ = _ := by
        obtain ⟨_,_,_,read,zero⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
        rw [Fin.sum_univ_castSucc,zero _ _ rfl,mul_zero,add_zero]
        apply Finset.sum_congr rfl
        intro j _
        rw [read x (Fin.castAdd I.k (Fin.cast h.1.symm j.castSucc)) (Fin.castAdd J.k j) (.inl ⟨j.isLt,rfl⟩)]
  simp only [StageHistory.value,PacketFormula.value,FloorPlan.logUnit_value,← sum]

private theorem strict_cast {m m' : ℕ} (same : m' = m) (γ : Space m)
    (pos : 0 < exponentOfCoordinates m γ) : 0 < exponentOfCoordinates m' (γ ∘ Fin.cast same) := by
  subst m'
  exact pos

private theorem vector_cast_heq {m m' : ℕ} (same : m' = m) (γ : Space m) : HEq (γ ∘ Fin.cast same) γ := by
  subst m'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the physically calibrated logarithmic width to an
actual zero section, with the exact current value on every admitted
lower input. -/
theorem log_width_on_section_receipt (u : StageWidth I) (c : Option (ℝ × Space I.n))
    (form : u.unit = match c with | none => .const 1 | some (a,v) => .logUnit a v) :
    ∃ (v : StageWidth J), HEq v.exponent u.exponent ∧ v.Regular J ∧ v.moderateUnit J ∧ v.logRemainder J ∧
      (v.unit = match c with | none => .const 1 | some (a,v) => .logUnit a (fun j => v (Fin.cast h.1.symm j.castSucc))) ∧
      ∀ x ∈ J.field.core.realDomain, v.current J x = u.current I (I.inputAt J h.2.2.2.1 x) := by
  have same : J.m = I.m := h.2.2.2.1.current.choose
  let ν := u.exponent ∘ Fin.cast same
  have strict := strict_cast same u.exponent u.strict
  have exponent : HEq ν u.exponent := vector_cast_heq same u.exponent
  have mono (x : Space (J.n+J.k)) (hx : x ∈ J.field.core.realDomain) :
      monomialValue I.field u.exponent (I.inputAt J h.2.2.2.1 x) = monomialValue J.field ν x := by
    have read := h.2.2.2.1.read_monomial same ν x hx
    have coeff : ν ∘ Fin.cast same.symm = u.exponent := by
      funext i
      simp [ν,Function.comp_def]
    rw [coeff] at read
    exact read
  cases c with
  | none =>
    have eq : u.unit = .const 1 := form
    let w : StageWidth J := ⟨ν,strict,.const 1⟩
    have log : w.logRemainder J := Or.inl rfl
    refine ⟨w,exponent,Width.regular_of_log J w log,OpeningCharge.constant_admitted _ _ _,log,rfl,?_⟩
    intro x hx
    rw [Width.current_product,Width.current_product,eq]
    simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    change J.history.value (.const 1) x * monomialValue J.field ν x =
      I.history.value (.const 1) (I.inputAt J h.2.2.2.1 x) * monomialValue I.field u.exponent (I.inputAt J h.2.2.2.1 x)
    rw [mono x hx]
    rfl
  | some cv =>
    rcases cv with ⟨c,v⟩
    have eq : u.unit = .logUnit c v := form
    let coeff : Space J.n := fun j => v (Fin.cast h.1.symm j.castSucc)
    let w : StageWidth J := ⟨ν,strict,.logUnit c coeff⟩
    have log : w.logRemainder J := Or.inr ⟨c,coeff,rfl⟩
    refine ⟨w,exponent,Width.regular_of_log J w log,OpeningCharge.log_admitted _ _ _ c coeff,log,rfl,?_⟩
    intro x hx
    rw [Width.current_product,Width.current_product,eq]
    simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    change J.history.value (.logUnit c coeff) x * monomialValue J.field ν x =
      I.history.value (.logUnit c v) (I.inputAt J h.2.2.2.1 x) * monomialValue I.field u.exponent (I.inputAt J h.2.2.2.1 x)
    rw [mono x hx,h.full_affine_log_unit]

/-- The restricted logarithmic unit with its affine remainder
specified by the ordinary coefficient projection. -/
theorem mapped_log_width_on_section (u : StageWidth I) (c : Option (ℝ × Space I.n))
    (form : u.unit = match c with | none => .const 1 | some (a,v) => .logUnit a v) :
    let c' := c.map fun cv => (cv.1,fun j : Fin J.n => cv.2 (Fin.cast h.1.symm j.castSucc))
    ∃ (v : StageWidth J), HEq v.exponent u.exponent ∧ v.Regular J ∧ v.moderateUnit J ∧ v.logRemainder J ∧
      (v.unit = match c' with | none => .const 1 | some (a,v) => .logUnit a v) ∧
      ∀ x ∈ J.field.core.realDomain, v.current J x = u.current I (I.inputAt J h.2.2.2.1 x) := by
  cases c with
  | none =>
    obtain ⟨w,exp,reg,moderate,log,unit,read⟩ := h.log_width_on_section_receipt u none form
    exact ⟨w,exp,reg,moderate,log,unit,read⟩
  | some cv =>
    obtain ⟨w,exp,reg,moderate,log,unit,read⟩ := h.log_width_on_section_receipt u (some cv) form
    exact ⟨w,exp,reg,moderate,log,unit,read⟩

/-- The exact current width on the selected lower section. -/
theorem log_width_on_section (u : StageWidth I) (form : u.logRemainder I) :
    ∃ (v : StageWidth J), HEq v.exponent u.exponent ∧ v.Regular J ∧ v.moderateUnit J ∧ v.logRemainder J ∧
      ∀ x ∈ J.field.core.realDomain, v.current J x = u.current I (I.inputAt J h.2.2.2.1 x) := by
  rcases form with eq | ⟨c,v,eq⟩
  · obtain ⟨w,exp,reg,moderate,log,_,read⟩ := h.log_width_on_section_receipt u none eq
    exact ⟨w,exp,reg,moderate,log,read⟩
  · obtain ⟨w,exp,reg,moderate,log,_,read⟩ := h.log_width_on_section_receipt u (some (c,v)) eq
    exact ⟨w,exp,reg,moderate,log,read⟩

#print axioms full_affine_log_unit
#print axioms log_width_on_section_receipt
#print axioms mapped_log_width_on_section
#print axioms log_width_on_section

end Hilbert16.CleanRoom.SectionOf
