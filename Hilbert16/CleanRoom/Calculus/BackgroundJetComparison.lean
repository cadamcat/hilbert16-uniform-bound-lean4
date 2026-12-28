import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Comparison of controlled backgrounds at one column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

/-- Two controlled backgrounds with equal reference jets at a column are
close there, with the successive Taylor remainder orders for vertical jets.
See `02-flags.tex:352–364,735–747` and `04-calculus.tex:795–803`. -/
theorem controlledBackground_jetDifference_le {N : ℕ} (B D : ControlledBackground N)
    (u v : ℝ) (inB : (u : ℂ) + Complex.I * v ∈ B.domain)
    (inD : (u : ℂ) + Complex.I * v ∈ D.domain)
    (jets : ∀ a ≤ N, realJet a B.reference u = realJet a D.reference u)
    (a : ℕ) (order : a ≤ N) :
    ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
      realJet a (fun w => D.value ((u : ℂ) + Complex.I * w)) v‖ ≤
      (B.constant + D.constant) * |v| ^ (N + 1 - a) := by
  have Taylor : realTaylor N B.reference u = realTaylor N D.reference u := by
    funext w
    unfold realTaylor
    apply Finset.sum_congr rfl
    intro r hr
    rw [jets r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  let first := realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v
  let second := realJet a (fun w => D.value ((u : ℂ) + Complex.I * w)) v
  let center := realJet a (realTaylor N D.reference u) v
  have bndB : ‖first - center‖ ≤ B.constant * |v| ^ (N + 1 - a) := by
    change ‖first - realJet a (realTaylor N D.reference u) v‖ ≤ _
    rw [← Taylor]
    exact B.comparison a order u v inB
  have bndD : ‖second - center‖ ≤ D.constant * |v| ^ (N + 1 - a) :=
    D.comparison a order u v inD
  have split : first - second = (first - center) + (center - second) := by abel
  change ‖first - second‖ ≤ _
  rw [split, add_mul]
  apply (norm_add_le _ _).trans (add_le_add bndB _)
  rw [norm_sub_rev center second]
  exact bndD

/-- The value comparison uses only the reference jets and domains at
the tested point. See `02-flags.tex:735–747` and `04-calculus.tex:795–803`. -/
theorem controlledBackground_difference_le {N : ℕ} (B D : ControlledBackground N)
    {z : ℂ} (inB : z ∈ B.domain) (inD : z ∈ D.domain)
    (jets : ∀ a ≤ N, realJet a B.reference z.re = realJet a D.reference z.re) :
    ‖B.value z - D.value z‖ ≤ (B.constant + D.constant) * |z.im| ^ (N + 1) := by
  have assemble : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have bnd := controlledBackground_jetDifference_le B D z.re z.im
    (assemble.symm ▸ inB) (assemble.symm ▸ inD) jets 0 (Nat.zero_le N)
  simpa only [realJet, Function.iterate_zero, id_eq, assemble, Nat.sub_zero] using bnd

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The common control constant bounds the real background derivative at
every column in a reference band's domain. See `02-flags.tex:352–364,751–760`
and `04-calculus.tex:46–57,795–803`. -/
theorem controlledBackground_reference_derivative_le (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (band l : Fin m) {z : ℂ}
    (inBand : z ∈ ((A.test i).geometry.room sign band).domain) :
    |deriv (fun u => (A.test i).path.referenceBackground u l) z.re| ≤ A.commonBound := by
  let B := A.backgroundControl i sign band l
  let f := fun u => (A.test i).path.referenceBackground u l
  have assemble : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have inB : (z.re : ℂ) + Complex.I * z.im ∈ B.domain :=
    assemble.symm ▸ A.background_domain i sign band l ⟨inBand, (A.test i).cut_le_re_of_mem_room inBand⟩
  have bound := (B.real_jet_bound 1 (by omega) z.re ⟨z.im, inB⟩).trans
    (A.background_bound i sign band l)
  have ref : B.reference = fun u => (f u : ℂ) := funext (A.background_reference i sign band l)
  have smooth : DifferentiableAt ℝ f z.re :=
    ((contDiff_pi.mp (A.test i).path.referenceBackground_smooth l).differentiable (by simp)) _
  rw [ref, show realJet 1 (fun u => (f u : ℂ)) = deriv (fun u => (f u : ℂ)) by simp [realJet],
    smooth.hasDerivAt.ofReal_comp.deriv, Complex.norm_real, Real.norm_eq_abs] at bound
  exact bound

#print axioms controlledBackground_jetDifference_le
#print axioms controlledBackground_difference_le
#print axioms controlledBackground_reference_derivative_le

end Hilbert16.CleanRoom
