import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.GlobalSourceValues
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Exact original transitions for an affine source -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A child prefix is zero exactly when its original prefix and extracted
coordinate are both zero. -/
theorem PacketLabel.child_prefix_zero {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).2 = 0 ↔ α = 0 ∧ a = 0 := by
  change (Fin.snoc α a : Space (j.val + 1)) = 0 ↔ α = 0 ∧ a = 0
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i.castSucc
      simpa using hi
    · have hi := congrFun h (Fin.last j.val)
      simpa using hi
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp

theorem PacketFormula.eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

theorem PacketFormula.mem_atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

theorem PacketFormula.regular_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Unit F n b) (i₀ : Fin n)
  (coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
  (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
    (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)

include coverage actual

/-- The original raw values of the affine chart glue to their exact
literal formulas, including all zero raw prefixes. -/
theorem affineRawSourceValues (sign : Bool) (α : PacketLabel m) :
    packetSourceValues C (.raw sign α) =
      (fun x => if α.2 = 0 then x (Fin.castAdd k i₀) else 0) := by
  apply (C.raw sign α).globalSourceValue_eq
  · intro x
    obtain ⟨r⟩ := coverage sign α x
    exact ⟨r.representative, r.contains⟩
  · exact actual sign α

/-- The actual nonzero zero-child function cannot be absent from its
original child set. No formal positivity or extracted-coefficient premise
is needed. Source: 03-separation.tex:62–76; 04-calculus.tex:101–127. -/
theorem affineZeroChild_mem (sign : Bool) (j : Fin m) : 0 ∈ C.tree.children sign j 0 := by
  classical
  by_contra absent
  let x : ComplexSpace (n + k) := Pi.single (Fin.castAdd k i₀) 1
  obtain ⟨r⟩ := coverage sign (PacketLabel.child j 0 0) x
  have hzero := C.absent_raw sign j 0 0 absent r.representative x r.contains
  have hvalue := actual sign (PacketLabel.child j 0 0) r.representative x r.contains
  have zeroPrefix : (PacketLabel.child j 0 0).2 = 0 := (PacketLabel.child_prefix_zero j 0 0).mpr ⟨rfl, rfl⟩
  rw [ite_eq_left zeroPrefix] at hvalue
  have hone : x (Fin.castAdd k i₀) = 1 := Pi.single_eq_same _ _
  exact zero_ne_one (hzero.symm.trans (hvalue.trans hone))

/-- All original affine transitions cancel exactly in the ambient
coordinates. Every nonzero extracted child contributes its actual zero
function; the zero child is retained by the positive preselected cutoff.
Source: 04-calculus.tex:101–127,245–313. -/
theorem affineSourceTransition_zero {R : PacketRequest m n k b} (P : InitialSourcePlan C R)
    (t : TransitionRequest m) (ht : t ∈ P.working.transitions) :
    (PacketFormula.transition t.sign t.band t.prefixValues (P.truncation t ht).terms.toList).eval
      (packetSourceValues C) = 0 := by
  classical
  let terms := (P.truncation t ht).terms
  have rawValue : ∀ sign α x, packetSourceValues C (.raw sign α) x =
      if α.2 = 0 then x (Fin.castAdd k i₀) else 0 := by
    intro sign α x
    exact congrFun (affineRawSourceValues C i₀ coverage actual sign α) x
  funext x
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    PacketFormula.eval_sum, List.map_map, Function.comp_def, Finset.sum_map_toList, rawValue,
    PacketLabel.child_prefix_zero]
  by_cases zeroPrefix : t.prefixValues = 0
  · have hzero : (0 : ℝ) ∈ terms := (P.truncation t ht).exact_terms 0 |>.mpr
      ⟨by simpa only [zeroPrefix] using affineZeroChild_mem C i₀ coverage actual t.sign t.band,
        P.truncation_positive t ht⟩
    simp [zeroPrefix, mul_ite, hzero, terms]
  · simp [zeroPrefix]

/-- The actual source functions and the preselected finite domains give the
full differentiated transition with zero remainder, for one controlled
family. Source: 04-calculus.tex:101–127,245–313. -/
def affineSourceTransition {R : PacketRequest m n k b} (P : InitialSourcePlan C R)
    {ι : Type} (A : ControlledPacketTests F b P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m)
    (ht : t ∈ P.working.transitions) (H : RateThreshold m)
    (cover : ∀ i z, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (K : ℝ) (hK : 0 ≤ K) :
    UniformTransition A E t H K := by
  classical
  let Q := P.truncation t ht
  let f : PacketFormula C := PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  let v := packetSourceValues C
  have atoms : ∀ a ∈ f.atoms, a = .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∨
      ∃ γ ∈ Q.terms, a = .logarithm t.sign t.band t.band ∨
        a = .raw t.sign (PacketLabel.child t.band t.prefixValues γ) := by
    intro a ha
    simpa [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.mem_atoms_sum] using ha
  have domains : ∀ i a, a ∈ f.atoms →
      (A.test i).admittedRegion H t.sign t.band .fringe ⊆ a.domain (E i) := by
    intro i a ha
    rcases atoms a ha with rfl | ⟨γ, hγ, rfl | rfl⟩
    · exact fun z hz => (cover i z hz.2).1 _ _
        (Or.inl ⟨t.band, _, rfl, P.parent_requested t ht, BandRoom.fringe_subset_belowSide _ hz.1⟩)
    · exact fun _ hz => hz.1.1
    · exact fun z hz => (cover i z hz.2).1 _ _
        (Or.inr ⟨_, P.child_use t ht γ hγ, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz.1⟩)
  have values : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x := by
    intro a ha r x hx
    exact packetSourceValues_actual C a r hx
  have regular : ∀ x, f.RegularAt v x := by
    intro x
    simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.RegularAt, PacketFormula.regular_sum]
  have formula_zero : f.eval v = 0 := affineSourceTransition_zero C i₀ coverage actual P t ht
  refine
    { truncation := Q
      truncation_terms := P.truncation_terms t ht
      evaluation := fun i => formulaEvaluationOfActualSources (E i) f
        ((A.test i).admittedRegion H t.sign t.band .fringe) v (domains i) values regular
      estimate := ?_ }
  intro i word hw z hz
  rw [formulaEvaluationOfActualSources_zero (E i) f _ v (domains i) values regular formula_zero,
    norm_zero]
  exact mul_nonneg hK (Real.exp_pos _).le

#print axioms PacketLabel.child_prefix_zero
#print axioms affineRawSourceValues
#print axioms affineZeroChild_mem
#print axioms affineSourceTransition_zero
#print axioms affineSourceTransition

end Hilbert16.Blueprint
