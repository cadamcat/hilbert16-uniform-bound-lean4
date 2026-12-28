import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketDesign.DerivativeCore
/-! # Vanishing of independent jets in discarded free coordinates -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

private theorem fderiv_discarded_free {n k : ℕ} {f : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (node : Fin k → ℕ) (depth : ℕ)
    (hinv : ∀ x y, x ∈ U → y ∈ U →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      f x = f y)
    {x : ComplexSpace (n + k)} (hx : x ∈ U) (l : Fin k) (hl : node l < depth)
    (u : ℂ) : fderiv ℝ f x (Pi.single (Fin.natAdd n l) u) = 0 := by
  let v : ComplexSpace (n + k) := Pi.single (Fin.natAdd n l) u
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
      hline (by simp)
  have hconst : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] fun _ => f x := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U := by
      exact hline.continuousAt.eventually (by simpa using hU.mem_nhds hx)
    filter_upwards [hmem] with t ht
    apply hinv (x + t • v) x ht hx
    · intro j
      have hne : Fin.castAdd k j ≠ Fin.natAdd n l := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [v, hne]
    · intro j hj
      have hne : j ≠ l := by rintro rfl; omega
      simp [v, Fin.natAdd_inj, hne]
  calc
    _ = deriv (fun t : ℝ => f (x + t • v)) 0 := hcomp.deriv.symm
    _ = deriv (fun _ : ℝ => f x) 0 := hconst.deriv_eq
    _ = 0 := by simp

/-- Any occurrence of a discarded free direction kills the entire ordered
jet, including the derivatives taken before and after that occurrence. -/
theorem complexIndependentJet_discarded_free {Tag : Type} {n k : ℕ}
    (g : LiftedFunction Tag (n + k)) (node : Fin k → ℕ) (depth : ℕ)
    (hind : g.IndependentBefore node depth) (r : g.Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (l : Fin k) (imaginary : Bool)
    (hmem : (Fin.natAdd n l, imaginary) ∈ word) (hl : node l < depth)
    {x : ComplexSpace (n + k)} (hx : x ∈ g.domain r) :
    complexIndependentJet word (g.value r) x = 0 := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hmem
  have hzero : EqOn
      (complexIndependentJet ((Fin.natAdd n l, imaginary) :: after) (g.value r)) 0
      (g.domain r) := by
    intro y hy
    exact fderiv_discarded_free (g.domain_open r)
      (independentJet_smooth (g.domain_open r) (g.smooth r) after) node depth
      (Hilbert16.PacketDesign.complexIndependentJet_invariant
        (g.domain_open r) (g.smooth r) node depth (hind r) after) hy l hl
      (if imaginary then Complex.I else 1)
  rw [← independentJet_append]
  exact (Hilbert16.PacketDesign.complexIndependentJet_eqOn (g.domain_open r)
    hzero before hx).trans
      (congrFun (Hilbert16.PacketDesign.complexIndependentJet_zero before) x)

/-- Actual path evaluations retain the exact zero jet of a discarded free
direction; no estimate or threshold is needed. -/
theorem evaluation_jet_discarded_free {Tag : Type} {n k : ℕ}
    {g : LiftedFunction Tag (n + k)} (node : Fin k → ℕ) (depth : ℕ)
    (hind : g.IndependentBefore node depth) {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot (n + k))) (l : Fin k) (imaginary : Bool)
    (hmem : (Fin.natAdd n l, imaginary) ∈ word) (hl : node l < depth)
    {z : ℂ} (hz : z ∈ D) : E.jet word z = 0 := by
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  rw [(hlocal z ⟨hzW, hz⟩).2 word]
  exact complexIndependentJet_discarded_free g node depth hind r word l imaginary
    hmem hl (hlocal z ⟨hzW, hz⟩).1

end Hilbert16.AnalyticOperations
