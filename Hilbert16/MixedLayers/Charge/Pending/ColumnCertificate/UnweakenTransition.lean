import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Transition bounds under unchanged derivative demands -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Weakening at the same backstep leaves the domain of an atom unchanged. -/
private theorem packetAtom_domain_unweaken' {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (a : PacketAtom C) :
    a.domain (E.weaken h) = a.domain E := by
  cases a with
  | background sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | logarithm sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | _ => rfl

/-- Read a formula evaluation along a request with fewer demands and the same backstep as one
along the original request. Domains, lifts, local representatives and independent jets of the
weakened evaluation are those of the original one, so every field is copied. -/
private def FormulaEvaluation.unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (h : R.Refines O) (hB : R.backstep = O.backstep)
    (FE : FormulaEvaluation (E.weaken h) f D) : FormulaEvaluation E f D where
  atom_domains := fun a ha => by
    have hD := FE.atom_domains a ha
    rwa [packetAtom_domain_unweaken' E h hB] at hD
  jet := FE.jet
  local_formula := fun z hz => by
    simpa only [PacketAtom.evaluation_lift_weaken, PacketTest.weaken_input] using
      FE.local_formula z hz

/-- A formula evaluation restricts to any smaller domain with the same jets. -/
private def FormulaEvaluation.restrictDomain' {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {f : PacketFormula C} {D D' : Set ℂ}
    (FE : FormulaEvaluation E f D) (hD : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun a ha => hD.trans (FE.atom_domains a ha)
  jet := FE.jet
  local_formula := fun z hz => FE.local_formula z (hD hz)

/-- A transition bound for a weakened family also bounds the original family when all
its derivative words were retained. Rebuild each FormulaEvaluation with the old atom
inclusions, jet and local formula; weakening preserves every field these read. Copy the
truncation, and use hwords for the estimate's word membership. The original window lies in
the weakened one when the original backstep is at most the weakened one.
Source: `04-calculus.tex:95–127,245–313`. -/
theorem UniformTransition.exists_unweaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation C (T.test i)) (h : R.Refines O)
    (htaylor : R.taylorOrder = O.taylorOrder) (hwords : O.derivatives ⊆ R.derivatives)
    (hB : R.backstep = O.backstep)
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition (T.weaken h htaylor) (fun i => (E i).weaken h) t H K) :
    ∃ V : UniformTransition T E t H K, V.truncation = U.truncation := by
  have hsub : ∀ i, (T.test i).admittedRegion H t.sign t.band .fringe ⊆
      ((T.weaken h htaylor).test i).admittedRegion H t.sign t.band .fringe :=
    fun i _ hz => ⟨by
      change _ ∈ (((T.test i).weaken h).geometry.room t.sign t.band).fringe
      rw [(T.test i).weaken_room_of_backstep h hB]
      exact hz.1, (sub_le_sub_left hB.ge _).trans hz.2.1, hz.2.2⟩
  refine ⟨{ truncation := U.truncation
            truncation_terms := U.truncation_terms
            evaluation := fun i =>
              FormulaEvaluation.unweaken h hB ((U.evaluation i).restrict (hsub i))
            estimate := fun i word hword z hz =>
              U.estimate i word (hwords hword) z (hsub i hz) }, rfl⟩

end Hilbert16.Blueprint
