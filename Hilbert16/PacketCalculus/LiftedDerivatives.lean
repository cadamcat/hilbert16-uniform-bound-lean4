import Mathlib.Analysis.Calculus.ContDiff.Comp
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedEvaluation
/-!
# Independent derivatives of fixed lifted functions

All representatives and their domains are retained when differentiating.
The new evaluations use ambient derivative words before substituting a path.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {d : ℕ}

theorem independentJet_append (outer inner : List (ComplexDerivativeSlot d))
    (f : ComplexSpace d → ℂ) :
    complexIndependentJet outer (complexIndependentJet inner f) =
      complexIndependentJet (outer ++ inner) f := by
  induction outer with
  | nil => rfl
  | cons slot word ih => simp only [List.cons_append, complexIndependentJet, ih]

/-- Every fixed independent derivative is smooth on the same open room. -/
theorem independentJet_smooth {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons slot word ih =>
      exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- The same retained determination identifies every independent jet on
actual overlaps. -/
theorem independentJet_overlap (g : LiftedFunction Tag d)
    (r s : g.Representative) (htag : g.tag r = g.tag s)
    (word : List (ComplexDerivativeSlot d)) :
    Set.EqOn (complexIndependentJet word (g.value r))
      (complexIndependentJet word (g.value s)) (g.domain r ∩ g.domain s) := by
  intro x hx
  exact representative_jet_eq g ⟨r, hx.1, rfl⟩ ⟨s, hx.2, htag.symm⟩ word

/-- A fixed ambient derivative with exactly the original representative
domains and primitive determinations. Source: 04-calculus.tex:356–402. -/
def liftedIndependentJet (g : LiftedFunction Tag d)
    (word : List (ComplexDerivativeSlot d)) : LiftedFunction Tag d where
  Representative := g.Representative
  tag := g.tag
  domain := g.domain
  domain_open := g.domain_open
  value := fun r => complexIndependentJet word (g.value r)
  smooth := fun r => independentJet_smooth (g.domain_open r) (g.smooth r) word
  overlap := fun r s h => independentJet_overlap g r s h word

/-- Every original representative still covers the identical lifted point. -/
def jetRepresentativeAt {g : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (word : List (ComplexDerivativeSlot d)) :
    RepresentativeAt (liftedIndependentJet g word) lift x :=
  ⟨r.representative, r.contains, r.same_lift⟩

/-- All jets of the differentiated function are supplied by the original
ambient evaluation, with concatenated derivative words. -/
def liftedJetEvaluation {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (inner : List (ComplexDerivativeSlot d)) :
    LiftedEvaluation (liftedIndependentJet g inner) D input where
  lift := E.lift
  jet := fun outer => E.jet (outer ++ inner)
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hWz, htag, hlocal⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hWz, htag, ?_⟩
    intro w hw
    refine ⟨(hlocal w hw).1, ?_⟩
    intro outer
    exact ((hlocal w hw).2 (outer ++ inner)).trans
      (congrFun (independentJet_append outer inner (g.value r)).symm (input w))

theorem liftedJetEvaluation_lift {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) :
    (liftedJetEvaluation E word).lift = E.lift := rfl

theorem liftedJetEvaluation_jet {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (outer inner : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (liftedJetEvaluation E inner).jet outer z = E.jet (outer ++ inner) z := rfl

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.independentJet_append
#print axioms Hilbert16.PacketCalculus.independentJet_smooth
#print axioms Hilbert16.PacketCalculus.independentJet_overlap
#print axioms Hilbert16.PacketCalculus.liftedIndependentJet
#print axioms Hilbert16.PacketCalculus.jetRepresentativeAt
#print axioms Hilbert16.PacketCalculus.liftedJetEvaluation
