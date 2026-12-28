import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-!
# Atoms and regularity of the normalized coupled formula

The normalization uses only the raw prefix and the current-band logarithms.
Finite sums, products and exponentials are regular on every local choice
of representatives.
Source: 03-separation.tex:270–294; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Atoms of a finite sum are the atoms of its summands. -/
theorem atoms_sum (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = (fs.map PacketFormula.atoms).flatten := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    rw [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
    have hfold : (List.foldr PacketFormula.add (.constant 0) fs).atoms =
        (PacketFormula.sum fs).atoms := by simp [PacketFormula.sum]
    rw [hfold, ih]
    simp

/-- A normalization atom is one current-band logarithm. -/
theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m) :
    (PacketFormula.normalization sign j ν).atoms =
      (List.ofFn fun i : Fin m => [PacketAtom.logarithm (C := C) sign j i]).flatten := by
  rw [PacketFormula.normalization, PacketFormula.atoms, atoms_sum, List.map_ofFn]
  refine congrArg List.flatten ?_
  refine congrArg List.ofFn ?_
  funext i
  simp [PacketFormula.atoms]

/-- The coupled formula uses the raw atom and one logarithm at each node. -/
theorem coupledFormula_atoms (sign : Bool) (j p : Fin m) (ell : Space m) :
    (coupledFormula sign j p ell).atoms =
      PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ::
        (List.ofFn fun i : Fin m => [PacketAtom.logarithm (C := C) sign j i]).flatten := by
  simp [coupledFormula, PacketFormula.atoms, normalization_atoms]

/-- Every atom of a coupled formula is its raw packet or a current logarithm. -/
theorem mem_coupledFormula_atoms (sign : Bool) (j p : Fin m) (ell : Space m)
    {a : PacketAtom C} (ha : a ∈ (coupledFormula sign j p ell).atoms) :
    a = .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∨
      ∃ i : Fin m, a = .logarithm sign j i := by
  rw [coupledFormula_atoms] at ha
  simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at ha
  rcases ha with rfl | ⟨l, ⟨i, hl⟩, ha⟩
  · exact Or.inl rfl
  · subst hl
    simp only [List.mem_singleton] at ha
    exact Or.inr ⟨i, ha⟩

/-- A constant multiple of an exponential atom is regular at every point. -/
theorem mul_constant_exp_atom_regular (c : ℂ) (a : PacketAtom C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.mul (.constant c) (.exp (.atom a))).RegularAt v x := by
  simp [PacketFormula.RegularAt]

/-- A sum of pointwise regular formulas is regular. -/
theorem regular_sum (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (h : ∀ f ∈ fs, f.RegularAt v x) : (PacketFormula.sum fs).RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    have hterm : (PacketFormula.sum (f :: fs)).RegularAt v x =
        (f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x) := by
      simp [PacketFormula.sum, List.foldr_cons, PacketFormula.RegularAt]
    rw [hterm]
    exact ⟨h f (by simp), ih fun g hg => h g (by simp [hg])⟩

/-- Normalization is regular for every ambient assignment. -/
theorem normalization_regular (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).RegularAt v x := by
  have hterm : (PacketFormula.normalization sign j ν).RegularAt v x =
      (PacketFormula.sum (List.ofFn fun i : Fin m =>
        PacketFormula.mul (.constant (ν i : ℂ))
          (.exp (.atom (.logarithm sign j i))))).RegularAt v x := by
    simp [PacketFormula.normalization, PacketFormula.RegularAt]
  rw [hterm]
  refine regular_sum _ _ _ ?_
  intro f hf
  rw [List.mem_ofFn] at hf
  rcases hf with ⟨i, rfl⟩
  exact mul_constant_exp_atom_regular _ _ _ _

/-- The first-band coupled formula is regular for every ambient assignment. -/
theorem coupledFormula_regular (sign : Bool) (j p : Fin m) (ell : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell).RegularAt v x := by
  have hterm : (coupledFormula sign j p ell).RegularAt v x =
      ((PacketFormula.atom (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)).RegularAt v x ∧
        (PacketFormula.normalization sign j
          (fun i => if j ≤ i ∧ i < p then ell i else 0)).RegularAt v x) := by
    simp [coupledFormula, PacketFormula.RegularAt]
  rw [hterm]
  exact ⟨by simp [PacketFormula.RegularAt], normalization_regular _ _ _ _ _⟩

end Hilbert16.PackageProofs.FiniteChildIsolation
