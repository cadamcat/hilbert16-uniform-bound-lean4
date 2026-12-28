import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationNumerics.Basic
/-! # The finite reverse polynomial divided by the current monomial

The term of degree zero gives one. In every other term one
transverse factor suffices to pay for the logarithmic loss of the
relative jet. A remaining half power of the strict monomial
separates the difference from order zero.
Source: `05-elimination.tex:120–131,156–173,264–281,295–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {w : ℕ → ℝ}

theorem relative_term_small (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {x : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (size : ∀ᶠ i in atTop, |x i| ≤ D * w i ^ 2)
    {f : ℕ → ℝ} {K : ℝ} (_hK : 0 ≤ K) {N : ℕ}
    (jets : ∀ᶠ i in atTop, |f i| ≤ K * (1 + |Real.log (w i)|) ^ N)
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun i => (-x i) ^ j * f i / w i) atTop (𝓝 0) := by
  have right : Tendsto w atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim, pos⟩
  have small := ((tendsto_logLoss_mul_pow_nhdsGT N 1 le_rfl).comp right).const_mul (D * K)
  rw [mul_zero] at small
  have tiny : Tendsto (fun i => D * w i ^ 2) atTop (𝓝 0) := by
    simpa using (lim.pow 2).const_mul D
  refine squeeze_zero_norm' ?_ small
  filter_upwards [size, jets, pos, tiny.eventually (gt_mem_nhds one_pos)] with i hi hb hp ht
  have pow := (pow_le_of_le_one (abs_nonneg _) (hi.trans ht.le) hj.ne').trans hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, abs_mul, abs_pow, abs_neg]
  refine (div_le_div_of_nonneg_right (mul_le_mul pow hb (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  simp only [Function.comp_apply, pow_one]
  field_simp

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {γ : Space I.m}

theorem Endpoint.Earlier.relative_taylor_limit (h : I.Earlier E)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point) w)
    (slot : Fin (I.n + I.k)) {D : ℝ} (hD : 0 ≤ D)
    (size : ∀ᶠ i in atTop, |I.inputAt E h (E.anchors.point i) slot| ≤ D * w i ^ 2)
    {depth : ℕ} (depth_pos : 0 < depth) :
    let f := monomialValue I.field γ
    let x := I.inputAt E h ∘ E.anchors.point
    Tendsto (fun i => (reverseTaylor slot depth f (x i) / f (x i) - 1) / w i) atTop (𝓝 0) := by
  intro f x
  cases depth with
  | zero => omega
  | succ j =>
    clear depth_pos
    induction j with
    | zero =>
      have nz (i) : f (x i) ≠ 0 := (Real.exp_pos _).ne'
      simpa only [reverseTaylor, Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, List.replicate_zero, ambientJet, div_self (nz _), sub_self, zero_div] using
        (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | succ j ih =>
      let v := List.replicate (j + 1) slot
      obtain ⟨K, hK, N, bound⟩ := h.relative_monomial_jet jets lim pos moderate v
        (by simp [v])
      have term := relative_term_small lim pos (x := fun i => x i slot) hD size
        (f := fun i => ambientJet v f (x i) / f (x i)) hK (N := N) bound (j + 1) (Nat.succ_pos _)
      have next := ih.add (term.div_const ((j + 1).factorial : ℝ))
      rw [zero_div, add_zero] at next
      refine next.congr fun i => ?_
      unfold reverseTaylor
      rw [Finset.sum_range_succ _ (j + 1)]
      unfold v
      ring

#print axioms relative_term_small
#print axioms Endpoint.Earlier.relative_taylor_limit

end Hilbert16.CleanRoom
