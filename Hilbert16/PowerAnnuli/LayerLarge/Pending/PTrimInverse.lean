import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LayerLarge.PTrim
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.PowerAnnuli.Long.TrimInverse
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# The product-step trim is a local diffeomorphism: `ptrimMap_hasDerivAt_ne`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Filter Hilbert16.Blueprint Hilbert16.BoxKernels
open scoped Topology

variable {r k : ℕ}

/-- Product step parameters with negated coefficient and ratio. -/
private def pflip (q : ClockPar r k) : ClockPar r k :=
  clockPar (-cpInc q) (-cpRatio q) (cpStart q) (cpOrd q)

@[simp] private theorem cpInc_pflip (q : ClockPar r k) : cpInc (pflip q) = -cpInc q := by
  simp [pflip]
@[simp] private theorem cpRatio_pflip (q : ClockPar r k) : cpRatio (pflip q) = -cpRatio q := by
  simp [pflip]
@[simp] private theorem cpStart_pflip (q : ClockPar r k) : cpStart (pflip q) = cpStart q := by
  simp [pflip]
@[simp] private theorem cpOrd_pflip (q : ClockPar r k) : cpOrd (pflip q) = cpOrd q := by
  simp [pflip]

namespace StepData

variable (S : StepData r k)

private theorem pflip_mem_pparams {q : ClockPar r k} (hq : q ∈ S.pparams) :
    pflip q ∈ S.pparams := by
  obtain ⟨h1, h2, h3⟩ := hq
  refine ⟨by simpa using h1, ?_, fun j => ?_⟩
  · simpa [abs_neg] using h2
  · simpa [abs_neg] using h3 j

private theorem cpInc_pnext (q : ClockPar r k) :
    cpInc (S.pnext q) = cpInc q * Real.exp (cpRatio q + S.e * S.pstep q) := by
  simp only [pnext, cpInc_clockPar]

private theorem cpRatio_pnext (q : ClockPar r k) :
    cpRatio (S.pnext q) = cpRatio q := by
  simp only [pnext, cpRatio_clockPar]

private theorem cpStart_pnext (q : ClockPar r k) :
    cpStart (S.pnext q) = fun j => cpStart q j * Real.exp (S.a j * cpRatio q + S.β j * S.pstep q) := by
  simp only [pnext, cpStart_clockPar]

private theorem cpOrd_pnext (q : ClockPar r k) :
    cpOrd (S.pnext q) = cpOrd q := by
  simp only [pnext, cpOrd_clockPar]

private theorem pfieldFn_flip_next (q : ClockPar r k) (τ y : ℝ) :
    S.pfieldFn (pflip (S.pnext q), τ, y) = -S.pfieldFn (q, 1 - τ, S.pstep q + y) := by
  have hprof : S.prof (pflip (S.pnext q)) τ y = S.prof q (1 - τ) (S.pstep q + y) := by
    funext j
    simp only [prof, cpStart_pflip, cpRatio_pflip, S.cpStart_pnext, S.cpRatio_pnext]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hargs : S.args (pflip (S.pnext q)) τ y = S.args q (1 - τ) (S.pstep q + y) := by
    simp only [args, hprof, cpOrd_pflip, S.cpOrd_pnext]
  simp only [pfieldFn]
  rw [hargs, cpRatio_pflip, cpInc_pflip, S.cpRatio_pnext, S.cpInc_pnext]
  have h2 : Real.exp (cpRatio q + S.e * S.pstep q) * Real.exp (-cpRatio q * τ + S.e * y) =
      Real.exp (cpRatio q * (1 - τ) + S.e * (S.pstep q + y)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -(cpInc q * Real.exp (cpRatio q + S.e * S.pstep q)) *
        Real.exp (-cpRatio q * τ + S.e * y) * S.field.realValue (S.args q (1 - τ) (S.pstep q + y))
      = -(cpInc q * (Real.exp (cpRatio q + S.e * S.pstep q) *
          Real.exp (-cpRatio q * τ + S.e * y))) *
          S.field.realValue (S.args q (1 - τ) (S.pstep q + y)) := by ring
    _ = _ := by rw [h2]; ring

private theorem pstep_flip_next {q : ClockPar r k} (hq : q ∈ S.pparams)
    (hq' : pflip (S.pnext q) ∈ S.pparams) : S.pstep (pflip (S.pnext q)) = -S.pstep q := by
  obtain ⟨hs0, hs⟩ := S.pflow.passage_spec (S.pmem_inputs hq)
  set y : ℝ → ℝ := S.pflow.passage q 0 with hy
  have hδ : y 1 = S.pstep q := rfl
  set z : ℝ → ℝ := fun τ => y (1 - τ) - S.pstep q with hz
  have hz0 : z 0 = 0 := by simp [hz, hδ]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hzd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt z (S.pfieldFn (pflip (S.pnext q), τ, z τ)) τ := by
    intro τ hτ
    have hd := (hs (1 - τ) (hmem τ hτ)).1
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    have hcomp := (hd.comp τ hc).sub_const (S.pstep q)
    rw [S.pfieldFn_flip_next]
    have hzτ : S.pstep q + z τ = y (1 - τ) := by simp [hz]
    rw [hzτ]
    have heq : z = fun x => (y ∘ HSub.hSub 1) x - S.pstep q := by
      funext x; simp [hz]
    rw [heq]
    convert hcomp using 1
    show -S.pfieldFn _ = S.pfieldFn _ * -1
    ring
  have hzc : ContinuousOn z (Icc 0 1) := fun τ hτ => (hzd τ hτ).continuousAt.continuousWithinAt
  have hu := S.pflow.actual_unique (S.pmem_inputs hq') z hz0 (fun τ hτ _ => hzd τ hτ) hzc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  have : S.pstep (pflip (S.pnext q)) = z 1 := h1.symm
  rw [this]
  simp only [hz, sub_self]
  rw [hs0]
  ring

private theorem pnext_flip_next {q : ClockPar r k} (hq : q ∈ S.pparams)
    (hq' : pflip (S.pnext q) ∈ S.pparams) : S.pnext (pflip (S.pnext q)) = pflip q := by
  have hst := S.pstep_flip_next hq hq'
  apply clockPar_ext
  · rw [S.cpInc_pnext, hst, cpInc_pflip, cpRatio_pflip, S.cpInc_pnext, S.cpRatio_pnext,
      cpInc_pflip]
    have hcalc : -(cpInc q * Real.exp (cpRatio q + S.e * S.pstep q)) *
        Real.exp (-cpRatio q + S.e * -S.pstep q) =
        -cpInc q * Real.exp (cpRatio q + S.e * S.pstep q + (-cpRatio q + S.e * -S.pstep q)) := by
      calc -(cpInc q * Real.exp (cpRatio q + S.e * S.pstep q)) *
            Real.exp (-cpRatio q + S.e * -S.pstep q)
          = -cpInc q * (Real.exp (cpRatio q + S.e * S.pstep q) *
            Real.exp (-cpRatio q + S.e * -S.pstep q)) := by ring
        _ = -cpInc q * Real.exp (cpRatio q + S.e * S.pstep q + (-cpRatio q + S.e * -S.pstep q)) := by
          rw [← Real.exp_add]
    have hz : cpRatio q + S.e * S.pstep q + (-cpRatio q + S.e * -S.pstep q) = 0 := by ring
    rw [hcalc, hz, Real.exp_zero, mul_one]
  · rw [S.cpRatio_pnext, cpRatio_pflip, S.cpRatio_pnext, cpRatio_pflip]
  · funext j
    rw [S.cpStart_pnext, hst, cpStart_pflip, cpRatio_pflip, S.cpStart_pnext, S.cpRatio_pnext,
      cpStart_pflip]
    simp only
    rw [mul_assoc, ← Real.exp_add]
    have : S.a j * cpRatio q + S.β j * S.pstep q + (S.a j * -cpRatio q + S.β j * -S.pstep q) = 0 := by
      ring
    rw [this, Real.exp_zero, mul_one]
  · rw [S.cpOrd_pnext, cpOrd_pflip, S.cpOrd_pnext, cpOrd_pflip]

private theorem pseq_formula (q : ClockPar r k) : ∀ i : ℕ,
    cpInc (S.pseq q i) = cpInc q * Real.exp (i * cpRatio q + S.e * S.ptotal i q) ∧
    cpRatio (S.pseq q i) = cpRatio q ∧
    cpStart (S.pseq q i) = (fun j => cpStart q j *
      Real.exp (S.a j * (i * cpRatio q) + S.β j * S.ptotal i q)) ∧
    cpOrd (S.pseq q i) = cpOrd q
  | 0 => by
    refine ⟨by simp [pseq, ptotal], rfl, ?_, rfl⟩
    funext j; simp [pseq, ptotal]
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := pseq_formula q i
    rw [S.pseq_succ, S.ptotal_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pnext, cpInc_clockPar, h1, h2]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    · simp [pnext, h2]
    · funext j
      simp only [pnext, cpStart_clockPar, h2, h3]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    · simp [pnext, h4]

private theorem pchain_flip (n : ℕ) (q : ClockPar r k) (hq : ∀ i ≤ n, S.pseq q i ∈ S.pparams) :
    ∀ i ≤ n, S.pseq (pflip (S.pseq q n)) i = pflip (S.pseq q (n - i)) ∧
      S.ptotal i (pflip (S.pseq q n)) = -(S.ptotal n q - S.ptotal (n - i) q)
  | 0, _ => by simp [pseq, ptotal]
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := pchain_flip n q hq i (by omega)
    have hni : n - i = (n - (i + 1)) + 1 := by omega
    have hp := hq (n - (i + 1)) (by omega)
    have hp' : pflip (S.pnext (S.pseq q (n - (i + 1)))) ∈ S.pparams := by
      rw [← S.pseq_succ, ← hni]
      exact S.pflip_mem_pparams (hq (n - i) (by omega))
    have hseq : S.pseq (pflip (S.pseq q n)) i = pflip (S.pnext (S.pseq q (n - (i + 1)))) := by
      rw [h1, hni, S.pseq_succ]
    refine ⟨?_, ?_⟩
    · rw [S.pseq_succ, hseq, S.pnext_flip_next hp hp']
    · rw [S.ptotal_succ, h2, hseq, S.pstep_flip_next hp hp']
      have : S.ptotal (n - i) q = S.ptotal (n - (i + 1)) q + S.pstep (S.pseq q (n - (i + 1))) := by
        rw [hni, S.ptotal_succ]
      rw [this]
      ring

private theorem ptotal_flip (n : ℕ) (q : ClockPar r k) (hq : ∀ i ≤ n, S.pseq q i ∈ S.pparams) :
    pflip (S.pseq q n) ∈ S.pchainDom n ∧ S.ptotal n (pflip (S.pseq q n)) = -S.ptotal n q := by
  have hc := S.pchain_flip n q hq
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [(hc i hi.le).1]
    exact S.pflip_mem_pparams (hq (n - i) (by omega))
  · rw [(hc n le_rfl).2, Nat.sub_self]
    simp [ptotal]

private theorem ptrimPar_analytic (π ℓ : ℝ) (χ : Space r) (O : Space k) (v : ℝ) :
    AnalyticAt ℝ (fun v => S.ptrimPar π ℓ χ O v) v := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l' => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [ptrimPar, clockPar, Fin.append_left]
        exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
      · simp only [ptrimPar, clockPar, Fin.append_left, Fin.append_right]
        exact analyticAt_const
    · simp only [ptrimPar, clockPar, Fin.append_left, Fin.append_right]
      exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  · simp only [ptrimPar, clockPar, Fin.append_right]
    exact analyticAt_const

private theorem pflip_seq_ptrimPar (n : ℕ) (π ℓ : ℝ) (χ : Space r) (O : Space k) (v : ℝ) :
    pflip (S.pseq (S.ptrimPar π ℓ χ O v) n) =
      S.ptrimPar (-π * Real.exp (n * ℓ)) (-ℓ) (fun j => χ j * Real.exp (S.a j * (n * ℓ))) O
        (S.ptrimMap n π ℓ χ O v) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.pseq_formula (S.ptrimPar π ℓ χ O v) n
  apply clockPar_ext
  · rw [cpInc_pflip, h1]
    simp only [ptrimPar, cpInc_clockPar, cpRatio_clockPar, ptrimMap]
    have hE : Real.exp (S.e * v) * Real.exp (n * ℓ + S.e * S.ptotal n (S.ptrimPar π ℓ χ O v)) =
        Real.exp (n * ℓ) * Real.exp (S.e * (v + S.ptotal n (S.ptrimPar π ℓ χ O v))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc - (π * Real.exp (S.e * v) * Real.exp (n * ℓ + S.e * S.ptotal n (S.ptrimPar π ℓ χ O v)))
        = -π * (Real.exp (S.e * v) * Real.exp (n * ℓ + S.e * S.ptotal n (S.ptrimPar π ℓ χ O v))) := by ring
      _ = -π * (Real.exp (n * ℓ) * Real.exp (S.e * (v + S.ptotal n (S.ptrimPar π ℓ χ O v)))) := by rw [hE]
      _ = (-π * Real.exp (n * ℓ)) * Real.exp (S.e * (v + S.ptotal n (S.ptrimPar π ℓ χ O v))) := by ring
  · rw [cpRatio_pflip, h2]
    simp only [ptrimPar, cpRatio_clockPar]
  · rw [cpStart_pflip, h3]
    funext j
    simp only [ptrimPar, cpStart_clockPar, cpRatio_clockPar, ptrimMap]
    have hE : Real.exp (S.β j * v) * Real.exp (S.a j * (n * ℓ) + S.β j * S.ptotal n (S.ptrimPar π ℓ χ O v)) =
        Real.exp (S.a j * (n * ℓ)) * Real.exp (S.β j * (v + S.ptotal n (S.ptrimPar π ℓ χ O v))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc χ j * Real.exp (S.β j * v) *
          Real.exp (S.a j * (n * ℓ) + S.β j * S.ptotal n (S.ptrimPar π ℓ χ O v))
        = χ j * (Real.exp (S.β j * v) *
          Real.exp (S.a j * (n * ℓ) + S.β j * S.ptotal n (S.ptrimPar π ℓ χ O v))) := by ring
      _ = χ j * (Real.exp (S.a j * (n * ℓ)) *
          Real.exp (S.β j * (v + S.ptotal n (S.ptrimPar π ℓ χ O v)))) := by rw [hE]
      _ = (χ j * Real.exp (S.a j * (n * ℓ))) *
          Real.exp (S.β j * (v + S.ptotal n (S.ptrimPar π ℓ χ O v))) := by ring
  · rw [cpOrd_pflip, h4]
    simp only [ptrimPar, cpOrd_clockPar]

private theorem ptrimMap_inverse (n : ℕ) (π ℓ : ℝ) (χ : Space r) (O : Space k) (v : ℝ)
    (hq : ∀ i ≤ n, S.pseq (S.ptrimPar π ℓ χ O v) i ∈ S.pparams) :
    S.ptrimPar (-π * Real.exp (n * ℓ)) (-ℓ) (fun j => χ j * Real.exp (S.a j * (n * ℓ))) O
      (S.ptrimMap n π ℓ χ O v) ∈ S.pchainDom n ∧
      S.ptrimMap n (-π * Real.exp (n * ℓ)) (-ℓ) (fun j => χ j * Real.exp (S.a j * (n * ℓ))) O
        (S.ptrimMap n π ℓ χ O v) = v := by
  obtain ⟨hdom, htot⟩ := S.ptotal_flip n (S.ptrimPar π ℓ χ O v) hq
  rw [S.pflip_seq_ptrimPar n π ℓ χ O v] at hdom htot
  refine ⟨hdom, ?_⟩
  show S.ptrimMap n π ℓ χ O v + S.ptotal n _ = v
  rw [htot]
  simp only [ptrimMap]
  ring

end StepData

/-- The product-step trim map has nonzero derivative where its chain and the
parameters after `n` steps are admitted. -/
theorem StepData.ptrimMap_hasDerivAt_ne (S : StepData r k) {n : ℕ}
    (hn : 0 < n) (π ℓ : ℝ) (χ : Space r) (O : Space k) (v₀ : ℝ)
    (hq : ∀ i ≤ n, S.pseq (S.ptrimPar π ℓ χ O v₀) i ∈ S.pparams) :
    ∃ d : ℝ, HasDerivAt (S.ptrimMap n π ℓ χ O) d v₀ ∧ d ≠ 0 := by
  have _ := hn
  set q : ℝ → ClockPar r k := fun v => S.ptrimPar π ℓ χ O v with hqdef
  have hqan : ∀ v, AnalyticAt ℝ q v := fun v => S.ptrimPar_analytic π ℓ χ O v
  have hdom0 : q v₀ ∈ S.pchainDom n := fun i hi => hq i hi.le
  have hΦan : ∀ v, q v ∈ S.pchainDom n → AnalyticAt ℝ (S.ptrimMap n π ℓ χ O) v := fun v hv =>
    analyticAt_id.add (AnalyticAt.comp (g := S.ptotal n) (S.ptotal_analytic n _ hv) (hqan v))
  set w₀ := S.ptrimMap n π ℓ χ O v₀ with hw₀
  obtain ⟨hdom', -⟩ := S.ptrimMap_inverse n π ℓ χ O v₀ hq
  set π' := -π * Real.exp (n * ℓ)
  set ℓ' := -ℓ
  set χ' : Space r := fun j => χ j * Real.exp (S.a j * (n * ℓ))
  have hΨan : AnalyticAt ℝ (S.ptrimMap n π' ℓ' χ' O) w₀ :=
    analyticAt_id.add (AnalyticAt.comp (g := S.ptotal n) (S.ptotal_analytic n _ hdom')
      (S.ptrimPar_analytic π' ℓ' χ' O w₀))
  have h1 := hΦan v₀ hdom0
  -- the admitted neighborhood
  have hU : ∀ᶠ v in 𝓝 v₀, ∀ i ≤ n, S.pseq (q v) i ∈ S.pparams := by
    have hA : ∀ᶠ v in 𝓝 v₀, q v ∈ S.pchainDom n :=
      (hqan v₀).continuousAt.preimage_mem_nhds ((S.pchainDom_open n).mem_nhds hdom0)
    have hsc : ContinuousAt (fun v => S.pseq (q v) n) v₀ :=
      (AnalyticAt.comp (g := fun q => S.pseq q n) (S.pseq_analytic n _ hdom0) (hqan v₀)).continuousAt
    have hB : ∀ᶠ v in 𝓝 v₀, S.pseq (q v) n ∈ S.pparams :=
      hsc.preimage_mem_nhds (S.pparams_open.mem_nhds (hq n le_rfl))
    filter_upwards [hA, hB] with v hv hv'
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact hv i h
    · rw [le_antisymm hi h]; exact hv'
  have hev : ∀ᶠ v in 𝓝 v₀, S.ptrimMap n π' ℓ' χ' O (S.ptrimMap n π ℓ χ O v) = v := by
    filter_upwards [hU] with v hv
    exact (S.ptrimMap_inverse n π ℓ χ O v hv).2
  refine ⟨deriv (S.ptrimMap n π ℓ χ O) v₀, h1.differentiableAt.hasDerivAt, ?_⟩
  intro h0
  have hcomp : HasDerivAt (fun v => S.ptrimMap n π' ℓ' χ' O (S.ptrimMap n π ℓ χ O v))
      (deriv (S.ptrimMap n π' ℓ' χ' O) w₀ * deriv (S.ptrimMap n π ℓ χ O) v₀) v₀ :=
    (show HasDerivAt (S.ptrimMap n π' ℓ' χ' O)
      (deriv (S.ptrimMap n π' ℓ' χ' O) w₀) (S.ptrimMap n π ℓ χ O v₀) from
        hΨan.differentiableAt.hasDerivAt).comp v₀ h1.differentiableAt.hasDerivAt
  have hid : HasDerivAt (fun v => S.ptrimMap n π' ℓ' χ' O (S.ptrimMap n π ℓ χ O v))
      1 v₀ := (hasDerivAt_id v₀).congr_of_eventuallyEq hev
  have := hcomp.unique hid
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end Hilbert16.PowerAnnuli
