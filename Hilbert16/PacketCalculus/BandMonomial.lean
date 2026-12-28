import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.TailScaleIndependence
/-!
# Actual band monomials and independent evaluations

Each band monomial uses the original current logarithms and backgrounds.
Its local coverage is constructed from the old packet evaluations on the
whole band; every new jet is an independent ambient derivative.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The smooth current monomial at its actual owning band.
Source: 04-calculus.tex:141–158,315–354. -/
def bandMonomial (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (γ : Space m) : LiftedFunction Tag (n + k) where
  Representative := CurrentRoom C sign band
  tag := CurrentRoom.lift
  domain := CurrentRoom.domain
  domain_open := CurrentRoom.domain_open
  value := fun R => R.monomialValue γ
  smooth := fun R => R.monomial_smooth γ
  overlap := fun R S h => R.monomial_overlap S h γ

theorem bandMonomial_first (C : PacketCore Tag F n b) (γ : Space m) :
    bandMonomial C true C.firstBand γ = currentMonomial C γ := rfl

/-- Vanishing earlier exponents give the exact discarded-coordinate
independence required of an actual raw prefix. -/
theorem bandMonomial_independent (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (γ : Space m) (earlier : ∀ i, i < band → γ i = 0) :
    (bandMonomial C sign band γ).IndependentBefore
      (fun l => (F.freeNode l).val) band.val := by
  intro R x y hx hy ordinary free
  exact R.tail_monomial_independent γ earlier x y hx hy ordinary free

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R}

/-- Every old band evaluation supplies simultaneous actual local coverage
of the new monomial on that entire band. No new atom-domain premise is used. -/
theorem bandMonomial_local_coverage (E : PacketEvaluation C T) (sign : Bool)
    (band : Fin m) (γ : Space m) :
    ∀ z ∈ (T.geometry.room sign band).domain,
      ∃ (W : Set ℂ) (r : (bandMonomial C sign band γ).Representative),
        IsOpen W ∧ z ∈ W ∧ (bandMonomial C sign band γ).tag r = E.lift sign band ∧
          ∀ w ∈ W ∩ (T.geometry.room sign band).domain,
            T.input w ∈ (bandMonomial C sign band γ).domain r := by
  classical
  intro z hz
  have hL := fun i : Fin m => (E.logarithm sign band i).locally_represented z hz
  have hB := fun i : Fin m => (E.background sign band i).locally_represented z hz
  choose WL rL hWL hLz hLtag hLrep using hL
  choose WB rB hWB hBz hBtag hBrep using hB
  let W : Set ℂ := (⋂ i, WL i) ∩ ⋂ i, WB i
  let room : CurrentRoom C sign band := {
    lift := E.lift sign band
    logarithm := rL
    background := rB
    logarithm_lift := fun i => (hLtag i).trans (E.logarithm_lift sign band i)
    background_lift := fun i => (hBtag i).trans (E.background_lift sign band i) }
  refine ⟨W, room,
    (isOpen_iInter_of_finite hWL).inter (isOpen_iInter_of_finite hWB), ?_, rfl, ?_⟩
  · exact ⟨mem_iInter.mpr hLz, mem_iInter.mpr hBz⟩
  · intro w hw
    have hw' : (∀ i, w ∈ WL i) ∧ ∀ i, w ∈ WB i := by
      simpa only [W, mem_inter_iff, mem_iInter] using hw.1
    change T.input w ∈ room.domain
    rw [CurrentRoom.mem_domain]
    exact ⟨fun i => (hLrep i w ⟨hw'.1 i, hw.2⟩).1,
      fun i => (hBrep i w ⟨hw'.2 i, hw.2⟩).1⟩

/-- A full independent evaluation is constructed on every original band. -/
def bandMonomialEvaluation (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (γ : Space m) : LiftedEvaluation (bandMonomial C sign band γ)
      (T.geometry.room sign band).domain T.input :=
  evaluationOfLocalCoverage _ _ _ (E.lift sign band)
    (bandMonomial_local_coverage E sign band γ)

/-- The retained lift is the original band's lift. -/
theorem bandMonomialEvaluation_lift (E : PacketEvaluation C T) (sign : Bool)
    (band : Fin m) (γ : Space m) :
    (bandMonomialEvaluation E sign band γ).lift = E.lift sign band := rfl

/-- The complete independent local formula clause for a band monomial at
arbitrary sign and band, ready for its packet atlas.
Source: 04-calculus.tex:95–109,315–354. -/
theorem bandMonomial_local_formula (C : PacketCore Tag F n b) (sign : Bool)
    (j : Fin m) (γ : Space m)
    (r : (bandMonomial C sign j γ).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (bandMonomial C sign j γ).domain r) :
    let f := PacketFormula.normalization sign j (fun i => -γ i)
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (bandMonomial C sign j γ).domain r ∧
      (∀ a ∈ f.atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = (bandMonomial C sign j γ).tag r ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, f.RegularAt v y) ∧
        Set.EqOn ((bandMonomial C sign j γ).value r) (f.eval v) W := by
  dsimp only
  refine ⟨r.domain, r.atomValues, r.domain_open, hx, Subset.rfl, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := (normalization_atoms _ _ _ _).mp ha
    refine ⟨r.logarithm i, r.logarithm_lift i,
      fun y hy => ((r.mem_domain y).mp hy).1 i, ?_⟩
    intro y _
    simp [CurrentRoom.atomValues, PacketAtom.function]
  · intro y _
    exact normalization_regular _ _ _ _ _
  · intro y _
    exact (r.monomial_formula γ y).symm

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.bandMonomial
#print axioms Hilbert16.PacketCalculus.bandMonomial_independent
#print axioms Hilbert16.PacketCalculus.bandMonomial_local_coverage
#print axioms Hilbert16.PacketCalculus.bandMonomialEvaluation
#print axioms Hilbert16.PacketCalculus.bandMonomialEvaluation_lift
#print axioms Hilbert16.PacketCalculus.bandMonomial_local_formula
