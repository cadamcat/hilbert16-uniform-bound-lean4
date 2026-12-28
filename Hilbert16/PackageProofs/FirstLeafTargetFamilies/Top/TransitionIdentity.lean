import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
/-!
# Scalar identities for finite normalized transitions

The original local representatives identify each transition's zeroth jet
with its literal finite scalar remainder. Extracting the current rate
leaves every later rate in the same current background.
Source: 03-separation.tex:132–147,237–244,1300–1326.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A local path evaluation supplies an ambient representative with the
same lift and all independent jets at the original input. -/
theorem leaf_sample_representative {Tag : Type} {s : ℕ} {g : LiftedFunction Tag s}
    {domain : Set ℂ} {input : ℂ → ComplexSpace s} (E : LiftedEvaluation g domain input)
    {z : ℂ} (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g E.lift (input z),
      ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := E.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

private theorem sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x =
      f.eval v x + (fs.map (fun g => g.eval v x)).sum
    rw [ih]

private theorem atom_value (E : PacketEvaluation C T) (a : PacketAtom C)
    (z : ℂ) (hz : z ∈ a.domain E) (W : Set (ComplexSpace (n + k)))
    (hx : T.input z ∈ W) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (actual : ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        EqOn (v a) (a.function.value r) W) :
    v a (T.input z) = (a.evaluation E).jet [] z := by
  obtain ⟨r, hr, hdom, hv⟩ := actual
  obtain ⟨s, hs⟩ := leaf_sample_representative (a.evaluation E) hz
  exact (hv hx).trans
    ((a.function.overlap r s.representative (hr.trans s.same_lift.symm)
      ⟨hdom hx, s.contains⟩).trans (hs []).symm)

/-- The zeroth transition jet is the actual scalar remainder in its own
band's background. Every retained child domain is supplied by the original
formula evaluation, even when its cutoff exceeds a planner's cutoff. -/
theorem leaf_transition_zeroth (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (α : Space p.val) (terms : Finset ℝ) (U : Set ℂ)
    (V : FormulaEvaluation E (PacketFormula.transition sign p α terms.toList) U)
    (z : ℂ) (hz : z ∈ U) (hroom : z ∈ (T.geometry.room sign p).domain) :
    V.jet [] z = E.transitionRemainder sign p α terms z := by
  classical
  obtain ⟨W, v, hW, hx, hatoms, hregular, hjets⟩ := V.local_formula z hz
  have hvalue := fun a ha => atom_value E a z (V.atom_domains a ha hz) W hx v (hatoms a ha)
  have hparent := hvalue (.raw sign ⟨p.castSucc, α⟩) (by
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.atoms])
  have hterms : ∀ a ∈ terms,
      Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign p p) (T.input z))) *
          v (.raw sign (PacketLabel.child p α a)) (T.input z) =
        Complex.exp (-(a : ℂ) * (T.geometry.determination sign p).scale p z) *
          (E.raw sign (PacketLabel.child p α a)).jet [] z := by
    intro a ha
    have hlog := hvalue (.logarithm sign p p) (by
      simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.atoms, List.mem_append, List.mem_singleton, List.not_mem_nil,
        false_or, sum_atoms, List.mem_map, Finset.mem_toList]
      exact Or.inr ⟨_, ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩)
    have hchild := hvalue (.raw sign (PacketLabel.child p α a)) (by
      simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.atoms, List.mem_append, List.mem_singleton, List.not_mem_nil,
        false_or, sum_atoms, List.mem_map, Finset.mem_toList]
      exact Or.inr ⟨_, ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩)
    rw [hlog, hchild]
    simp only [PacketAtom.evaluation]
    rw [E.logarithm_identity sign p p z hroom]
    rfl
  rw [hjets []]
  dsimp only [complexIndependentJet]
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, sum_eval, List.map_map]
  rw [hparent]
  simp only [Finset.sum_map_toList, Function.comp_apply, PacketFormula.eval,
    PacketAtom.evaluation, PacketEvaluation.transitionRemainder, PacketEvaluation.rawValue]
  simp only [neg_one_mul, sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl hterms


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
