import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-
Zero subtrees: real points in the zeroth piece interior.

Mathematical names only. A real point in a band room whose index has value
zero lies in the coupled interior at that piece: the lower strictness is
vacuous at index zero, and the upper strictness is the collar positivity.
This puts the real ray where the packet rate equals the determination
scale. Source: 03-separation.tex:270–294.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Real room points are interior at a zeroth piece. -/
theorem real_mem_piece_interior {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {p : Fin m}
    (j0 : Fin m) (h0 : j0.val = 0) (u : ℝ)
    (hrd : (((u : ℝ)) : ℂ) ∈ (G.room sign j0).domain) :
    (((u : ℝ)) : ℂ) ∈ coupledInterior G sign j0 p := by
  refine ⟨hrd, (fun h => False.elim ?_), fun _ => ?_⟩
  · omega
  · have hstart : (G.room sign j0).start < u := hrd.1
    have hc := (G.room sign j0).collar_small u hstart
    have hheight : signedHeight sign (((u : ℝ)) : ℂ) = 0 := by
      unfold signedHeight
      simp
    simp only [Complex.ofReal_re]
    rw [hheight]
    linarith

#print axioms real_mem_piece_interior

/-- The real ray eventually lies in every zeroth room domain. -/
theorem roomRay_eventually {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h0 : j.val = 0) :
    ∀ᶠ u in atTop, (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain := by
  filter_upwards [eventually_gt_atTop ((G.room sign j).start)] with u hu
  exact G.root_ray j h0 sign u hu

#print axioms roomRay_eventually

/-- Real points in a zeroth room lie in any later coupled domain. -/
theorem real_mem_coupledDomain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j p : Fin m)
    (hle : j ≤ p) (u : ℝ)
    (hstart : (G.room sign j).start < u)
    (hrm : (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain) :
    (((u : ℝ)) : ℂ) ∈ coupledDomain G sign p := by
  refine ⟨j, hle, hrm, ?_⟩
  have hheight : signedHeight sign (((u : ℝ)) : ℂ) = 0 := by
    unfold signedHeight
    simp
  have hc := (G.room sign j).collar_small u hstart
  have hcp := (G.room sign j).collar_positive u hstart
  have hsp := (G.room sign j).side_positive u hstart
  have hord := (G.room sign j).ordered u hstart
  by_cases hlt : j < p
  · simp only [hlt, ite_true, Complex.ofReal_re]
    rw [hheight]
    linarith [hc.1, hcp]
  · have hjp : j = p := le_antisymm hle (not_lt.mp hlt)
    subst hjp
    simp only [lt_irrefl, ite_false, Complex.ofReal_re]
    rw [hheight]
    linarith [hc.1, hcp, hsp, hord.2.1]

#print axioms real_mem_coupledDomain

/-- The real ray eventually lies in any later coupled domain. -/
theorem coupledDomain_ray_eventually {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j p : Fin m)
    (hle : j ≤ p) (h0 : j.val = 0) :
    ∀ᶠ u in atTop, (((u : ℝ)) : ℂ) ∈ coupledDomain G sign p := by
  filter_upwards [roomRay_eventually G sign j h0,
    eventually_gt_atTop ((G.room sign j).start)] with u hrm hst
  exact real_mem_coupledDomain G sign j p hle u hst hrm

#print axioms coupledDomain_ray_eventually

end Hilbert16.ZeroTargets
