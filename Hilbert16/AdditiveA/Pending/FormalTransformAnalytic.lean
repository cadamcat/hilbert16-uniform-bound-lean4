import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FiberInvAnalytic
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalSlopeAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal fiber coefficients are analytic -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma formalTransformFieldArgs_joint_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => formalFieldArgs S z.1 z.2) univ := by
  intro z hz
  apply AnalyticAt.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
      induction i using Fin.addCases with
      | left i =>
          have hcoord : AnalyticAt ℂ
              (fun w : FormalPoint S × ℂ =>
                w.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) z :=
            ((ContinuousLinearMap.proj (R := ℂ)
              (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))).analyticAt z.1).comp
                analyticAt_fst
          simpa [formalFieldArgs] using hcoord
      | right i =>
          have hv : AnalyticAt ℂ (fun w : FormalPoint S × ℂ => w.2) z := analyticAt_snd
          simpa [formalFieldArgs] using hv
  | right i =>
      have hcoord : AnalyticAt ℂ
          (fun w : FormalPoint S × ℂ =>
            w.1 (Fin.natAdd (S.slow.count + 1) i)) z :=
        ((ContinuousLinearMap.proj (R := ℂ)
          (Fin.natAdd (S.slow.count + 1) i)).analyticAt z.1).comp analyticAt_fst
      simpa [formalFieldArgs] using hcoord

private lemma formalTransformTrunc_joint_analytic (S : AdditiveASpec)
    {D : Set (FormalPoint S × ℂ)} {T : ℕ → FormalPoint S → ℂ → ℂ}
    {j : ℕ}
    (hT : ∀ i ≤ j, AnalyticOnNhd ℂ (fun p : FormalPoint S × ℂ => T i p.1 p.2) D) :
    AnalyticOnNhd ℂ
      (fun z : (FormalPoint S × ℂ) × ℂ =>
        formalTransformTrunc T j z.1.1 z.1.2 z.2) (D ×ˢ (univ : Set ℂ)) := by
  intro z hz
  have hEq : (fun w : (FormalPoint S × ℂ) × ℂ =>
      formalTransformTrunc T j w.1.1 w.1.2 w.2) =
      ∑ i ∈ Finset.range (j + 1), fun w : (FormalPoint S × ℂ) × ℂ =>
        T i w.1.1 w.1.2 * w.2 ^ i := by
    funext w
    simp [formalTransformTrunc]
  rw [hEq]
  apply Finset.analyticAt_sum (Finset.range (j + 1))
  intro i hi
  have hTi := hT i (by have := Finset.mem_range.mp hi; omega)
  have hcoef : AnalyticAt ℂ (fun p : FormalPoint S × ℂ => T i p.1 p.2) z.1 :=
    hTi z.1 hz.1
  have hcoef' : AnalyticAt ℂ
      (fun w : (FormalPoint S × ℂ) × ℂ => T i w.1.1 w.1.2) z :=
    hcoef.comp analyticAt_fst
  have hpow : AnalyticAt ℂ (fun w : (FormalPoint S × ℂ) × ℂ => w.2 ^ i) z :=
    analyticAt_snd.pow i
  change AnalyticAt ℂ
    (fun w : (FormalPoint S × ℂ) × ℂ => T i w.1.1 w.1.2 * w.2 ^ i) z
  exact hcoef'.mul hpow

private noncomputable def formalTransformHPartial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E × ℂ → ℂ) :
    ℕ → (E × ℂ) → ℂ
  | 0 => f
  | n + 1 => fun z => fderiv ℂ (formalTransformHPartial f n) z (0, (1 : ℂ))

private theorem formalTransformHPartial_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set (E × ℂ)} {f : E × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : ∀ n,
      AnalyticOnNhd ℂ (formalTransformHPartial f n) U := by
  intro n
  induction n with
  | zero => simpa [formalTransformHPartial] using hf
  | succ n ih =>
      have hderiv :
          AnalyticOnNhd ℂ (fun z => fderiv ℂ (formalTransformHPartial f n) z) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).comp_analyticOnNhd hderiv

private lemma formalTransformIteratedDeriv_eq_HPartial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (E × ℂ)}
    (hU : IsOpen U) {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (x : E) (t : ℂ) (hxt : (x, t) ∈ U) (n : ℕ) :
    iteratedDeriv n (fun h => f (x, h)) t = formalTransformHPartial f n (x, t) := by
  let V : Set ℂ := {h | (x, h) ∈ U}
  have hV : IsOpen V := by
    apply hU.preimage
    fun_prop
  have hEq : ∀ n, EqOn (iteratedDeriv n (fun h : ℂ => f (x, h)))
      (fun h => formalTransformHPartial f n (x, h)) V := by
    intro m
    induction m with
    | zero =>
        intro h hh
        simp [formalTransformHPartial]
    | succ m ih =>
        intro h hh
        calc
          iteratedDeriv (m + 1) (fun u : ℂ => f (x, u)) h =
              derivWithin (iteratedDeriv m (fun u : ℂ => f (x, u))) V h := by
                rw [iteratedDeriv_succ, derivWithin_of_isOpen hV hh]
          _ = derivWithin (fun u : ℂ => formalTransformHPartial f m (x, u)) V h :=
                derivWithin_congr ih (ih hh)
          _ = deriv (fun u : ℂ => formalTransformHPartial f m (x, u)) h :=
                derivWithin_of_isOpen hV hh
          _ = formalTransformHPartial f (m + 1) (x, h) := by
                have hanalytic : AnalyticAt ℂ (formalTransformHPartial f m) (x, h) :=
                  formalTransformHPartial_analytic hf m (x, h) hh
                have houter : HasFDerivAt (formalTransformHPartial f m)
                    (fderiv ℂ (formalTransformHPartial f m) (x, h)) (x, h) :=
                  hanalytic.differentiableAt.hasFDerivAt
                let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
                have hL : HasFDerivAt (fun u : ℂ => L u) L h := L.hasFDerivAt
                have hline : HasFDerivAt (fun u : ℂ => (x, u)) L h := by
                  convert hL.const_add (x, 0) using 1 <;> ext <;> simp [L]
                have hcomp := HasFDerivAt.comp h houter hline
                simpa [formalTransformHPartial, L, ContinuousLinearMap.comp_apply,
                  Function.comp_def] using hcomp.hasDerivAt.deriv
  exact hEq n (by simpa [V] using hxt)

private lemma formalTransformFieldArgs_mem_domain (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} {u : ℂ}
    (hY : Y ∈ formalRoom S ρ₀ η₀) (hu : u ∈ ball 0 (S.stateRadius / 4)) :
    formalFieldArgs S Y u ∈ S.field.domain := by
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  have hu' : ‖u‖ < S.stateRadius := by
    have hu'' : ‖u‖ < S.stateRadius / 4 := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    nlinarith [S.stateRadius_positive]
  change Fin.append (Fin.append X (fun _ : Fin 1 => u)) η ∈ S.field.domain
  exact S.larger_room X u η hX hu' hη

private lemma formalTransformTrunc_zero (S : AdditiveASpec) (j : ℕ)
    (Y : FormalPoint S) (u : ℂ) :
    formalTransformTrunc (formalTransform S) j Y u 0 = u := by
  classical
  unfold formalTransformTrunc
  rw [Finset.sum_eq_single 0]
  · simp [formalTransform_zero]
  · intro i hi hne
    simp [zero_pow hne]
  · intro hnot
    simp at hnot

private lemma formalTransformForcing_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hroom : IsOpen (formalRoom S ρ₀ η₀))
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {j : ℕ}
    (hT : ∀ i ≤ j, AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ => formalTransform S i p.1 p.2)
      (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4))) :
    AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ =>
        formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) j Y' p.2 h)
          j p.1) (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)) := by
  let D : Set (FormalPoint S × ℂ) :=
    formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)
  have hD : IsOpen D := hroom.prod isOpen_ball
  let P : (FormalPoint S × ℂ) × ℂ → ℂ := fun z =>
    formalTransformTrunc (formalTransform S) j z.1.1 z.1.2 z.2
  let W : Set ((FormalPoint S × ℂ) × ℂ) := D ×ˢ (univ : Set ℂ)
  let V : Set ((FormalPoint S × ℂ) × ℂ) :=
    {z | z ∈ W ∧ formalFieldArgs S z.1.1 (P z) ∈ S.field.domain}
  let G : (FormalPoint S × ℂ) × ℂ → ℂ := fun z =>
    formalField S z.1.1 (P z)
  have hP : AnalyticOnNhd ℂ P W := by
    simpa [P, W, D] using formalTransformTrunc_joint_analytic S hT
  have hWopen : IsOpen W := hD.prod isOpen_univ
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hbase : z ∈ W := hz.1
    have hbaseNhd := hWopen.mem_nhds hbase
    have hPz := hP z hbase
    have hargs : AnalyticAt ℂ
        (fun w : (FormalPoint S × ℂ) × ℂ => formalFieldArgs S w.1.1 (P w)) z := by
      have hformal := formalTransformFieldArgs_joint_analytic S
        (z.1.1, P z) (mem_univ _)
      exact AnalyticAt.comp₂ hformal (analyticAt_fst.comp analyticAt_fst) hPz
    have hdomainNhd := hargs.continuousAt.preimage_mem_nhds
      (S.field.domain_open.mem_nhds hz.2)
    apply Filter.mem_of_superset (Filter.inter_mem hbaseNhd hdomainNhd)
    intro w hw
    exact ⟨hw.1, hw.2⟩
  have hG : AnalyticOnNhd ℂ G V := by
    intro z hz
    have hPz := hP z hz.1
    have hargs : AnalyticAt ℂ
        (fun w : (FormalPoint S × ℂ) × ℂ => formalFieldArgs S w.1.1 (P w)) z := by
      have hformal := formalTransformFieldArgs_joint_analytic S
        (z.1.1, P z) (mem_univ _)
      exact AnalyticAt.comp₂ hformal (analyticAt_fst.comp analyticAt_fst) hPz
    have hfield : AnalyticAt ℂ S.field.value
        (formalFieldArgs S z.1.1 (P z)) := S.field.analytic _ hz.2
    have hfieldComp : AnalyticAt ℂ
        (S.field.value ∘ (fun w : (FormalPoint S × ℂ) × ℂ =>
          formalFieldArgs S w.1.1 (P w))) z := AnalyticAt.comp hfield hargs
    simpa [G, formalField, Function.comp_def] using hfieldComp
  have hpartial : AnalyticOnNhd ℂ (formalTransformHPartial G j) V :=
    formalTransformHPartial_analytic hG j
  have hpartialRoom : AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ => formalTransformHPartial G j (p, 0)) D := by
    apply hpartial.comp
      (by
        intro p hp
        exact (analyticAt_id.prod analyticAt_const))
    intro p hp
    have hpD := hp
    change p.1 ∈ formalRoom S ρ₀ η₀ ∧ p.2 ∈ ball 0 (S.stateRadius / 4) at hp
    have hPzero : P (p, 0) = p.2 := by
      exact formalTransformTrunc_zero S j p.1 p.2
    refine ⟨⟨hpD, mem_univ _⟩, ?_⟩
    rw [hPzero]
    exact formalTransformFieldArgs_mem_domain S hρS hηS hp.1 hp.2
  have hEq : EqOn
      (fun p : FormalPoint S × ℂ =>
        formalForcing S
          (fun Y' h => formalTransformTrunc (formalTransform S) j Y' p.2 h) j p.1)
      (fun p => formalTransformHPartial G j (p, 0) * (j.factorial : ℂ)⁻¹) D := by
    intro p hp
    have hpD := hp
    change p.1 ∈ formalRoom S ρ₀ η₀ ∧ p.2 ∈ ball 0 (S.stateRadius / 4) at hp
    have hPzero : P (p, 0) = p.2 := by
      exact formalTransformTrunc_zero S j p.1 p.2
    have hp0 : (p, 0) ∈ V := by
      refine ⟨⟨hpD, mem_univ _⟩, ?_⟩
      rw [hPzero]
      exact formalTransformFieldArgs_mem_domain S hρS hηS hp.1 hp.2
    have heq := formalTransformIteratedDeriv_eq_HPartial hVopen hG p 0 hp0 j
    change iteratedDeriv j
        (fun h => formalField S p.1
          (formalTransformTrunc (formalTransform S) j p.1 p.2 h)) 0 /
        (j.factorial : ℂ) = _
    rw [heq]
    simp [div_eq_mul_inv]
  intro p hp
  have hscaled : AnalyticAt ℂ
      (fun q => formalTransformHPartial G j (q, 0) * (j.factorial : ℂ)⁻¹) p :=
    (hpartialRoom p hp).mul analyticAt_const
  have heventually :
      (fun q : FormalPoint S × ℂ =>
        formalForcing S
          (fun Y' h => formalTransformTrunc (formalTransform S) j Y' q.2 h) j q.1) =ᶠ[nhds p]
      (fun q => formalTransformHPartial G j (q, 0) * (j.factorial : ℂ)⁻¹) := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact hEq hq
  exact hscaled.congr heventually.symm

private lemma formalTransformFiberDeriv_analytic (S : AdditiveASpec)
    {U : Set (FormalPoint S × ℂ)} (hU : IsOpen U)
    {F : FormalPoint S × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ (fun p => deriv (fun u => F (p.1, u)) p.2) U := by
  have hderiv : AnalyticOnNhd ℂ (fun p => fderiv ℂ F p) U := hF.fderiv_of_isOpen hU
  let eval : ((FormalPoint S × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (0, (1 : ℂ))
  have heval : AnalyticOnNhd ℂ (fun p => eval (fderiv ℂ F p)) U :=
    eval.comp_analyticOnNhd hderiv
  intro p hp
  have hEq : ∀ q ∈ U, deriv (fun u => F (q.1, u)) q.2 = eval (fderiv ℂ F q) := by
    intro q hq
    have houter := (hF q hq).differentiableAt.hasFDerivAt
    let L : ℂ →L[ℂ] FormalPoint S × ℂ := ContinuousLinearMap.inr ℂ (FormalPoint S) ℂ
    have hL : HasFDerivAt (fun u : ℂ => L u) L q.2 := L.hasFDerivAt
    have hline : HasFDerivAt (fun u : ℂ => (q.1, u)) L q.2 := by
      convert hL.const_add (q.1, 0) using 1 <;> ext <;> simp [L]
    have hcomp := HasFDerivAt.comp q.2 houter hline
    simpa [eval, L, ContinuousLinearMap.comp_apply, Function.comp_def] using
      hcomp.hasDerivAt.deriv
  have heventually :
      (fun q : FormalPoint S × ℂ => deriv (fun u => F (q.1, u)) q.2) =ᶠ[nhds p]
      (fun q => eval (fderiv ℂ F q)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hEq q hq
  exact (heval p hp).congr heventually.symm

private lemma formalTransformEulerParam_analytic (S : AdditiveASpec)
    {U : Set (FormalPoint S × ℂ)} (hU : IsOpen U)
    {F : FormalPoint S × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ
      (fun p => formalEuler S (fun Y' => F (Y', p.2)) p.1) U := by
  have hderiv : AnalyticOnNhd ℂ (fun p => fderiv ℂ F p) U := hF.fderiv_of_isOpen hU
  let eval : Fin (S.slow.count + 1) →
      ((FormalPoint S × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := fun i =>
    ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (Fin.castAdd S.ordinaryDimension i) 1, 0)
  let term : Fin (S.slow.count + 1) → FormalPoint S × ℂ → ℂ := fun i p =>
    (additiveSlowWeight S.slow i : ℂ) * p.1 (Fin.castAdd S.ordinaryDimension i) *
      eval i (fderiv ℂ F p)
  intro p hp
  have hsum : AnalyticAt ℂ (∑ i : Fin (S.slow.count + 1), term i) p := by
    apply Finset.analyticAt_sum Finset.univ
    intro i hi
    have hcoord : AnalyticAt ℂ
        (fun q : FormalPoint S × ℂ => q.1 (Fin.castAdd S.ordinaryDimension i)) p :=
      ((ContinuousLinearMap.proj (R := ℂ)
        (Fin.castAdd S.ordinaryDimension i)).analyticAt p.1).comp analyticAt_fst
    have heval : AnalyticAt ℂ (fun q => eval i (fderiv ℂ F q)) p :=
      ((eval i).comp_analyticOnNhd hderiv) p hp
    change AnalyticAt ℂ (fun q =>
      ((additiveSlowWeight S.slow i : ℂ) * q.1 (Fin.castAdd S.ordinaryDimension i)) *
        eval i (fderiv ℂ F q)) p
    exact (analyticAt_const.mul hcoord).mul heval
  have hfun : ∀ q ∈ U,
      formalEuler S (fun Y' => F (Y', q.2)) q.1 =
        ∑ i : Fin (S.slow.count + 1), term i q := by
    intro q hq
    have hslice : fderiv ℂ (fun Y' => F (Y', q.2)) q.1 =
        (fderiv ℂ F q).comp
          ((ContinuousLinearMap.id ℂ (FormalPoint S)).prod
            (0 : FormalPoint S →L[ℂ] ℂ)) := by
      have houter := (hF q hq).differentiableAt.hasFDerivAt
      let L : FormalPoint S →L[ℂ] FormalPoint S × ℂ :=
        (ContinuousLinearMap.id ℂ (FormalPoint S)).prod
          (0 : FormalPoint S →L[ℂ] ℂ)
      have hline : HasFDerivAt (fun Y' : FormalPoint S => (Y', q.2)) L q.1 := by
        convert (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1) using 1
        ext Y' <;> rfl
      have hcomp := houter.comp q.1 hline
      simpa [L, Function.comp_def] using hcomp.fderiv
    unfold formalEuler
    rw [hslice]
    simp [term, eval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have heventually :
      (fun q : FormalPoint S × ℂ =>
        formalEuler S (fun Y' => F (Y', q.2)) q.1) =ᶠ[nhds p]
      (∑ i : Fin (S.slow.count + 1), term i) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    simpa using hfun q hq
  exact hsum.congr heventually.symm

private lemma formalTransformDiagonal_inv_analytic (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρ1 : ρ₀ ≤ 1 / 2) :
    AnalyticOnNhd ℂ (fun Y => (formalDiagonal S Y)⁻¹) (formalRoom S ρ₀ η₀) := by
  have hdiag : AnalyticOnNhd ℂ (formalDiagonal S) univ := by
    intro Y hY
    change AnalyticAt ℂ (fun Z : FormalPoint S => (S.sign : ℂ) *
      (1 + Z (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)))) Y
    have hcoord := ((ContinuousLinearMap.proj (R := ℂ)
      (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))).analyticAt Y)
    exact analyticAt_const.mul (analyticAt_const.add hcoord)
  have hdiag_ne : ∀ Y ∈ formalRoom S ρ₀ η₀, formalDiagonal S Y ≠ 0 := by
    intro Y hY
    have hZ : ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ < 1 := by
      calc
        ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤
            ‖fun i : Fin (S.slow.count + 1) =>
              Y (Fin.castAdd S.ordinaryDimension i)‖ :=
          norm_le_pi_norm
            (fun i : Fin (S.slow.count + 1) =>
              Y (Fin.castAdd S.ordinaryDimension i)) (Fin.last S.slow.count)
        _ < ρ₀ := hY.1
        _ ≤ 1 / 2 := hρ1
        _ < 1 := by norm_num
    have hsum :
        (1 : ℂ) + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) ≠ 0 := by
      intro hz
      have hz' : Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) + 1 = 0 := by
        simpa [add_comm] using hz
      have hminus : Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = -1 :=
        eq_neg_of_add_eq_zero_left hz'
      have hnorm :
          ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ = 1 := by
        rw [hminus]
        simp
      exact (ne_of_lt hZ) hnorm
    have hsign : (S.sign : ℂ) ≠ 0 := by
      rcases S.sign_choice with h | h <;> simp [h]
    change (S.sign : ℂ) *
        (1 + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))) ≠ 0
    exact mul_ne_zero hsign hsum
  intro Y hY
  exact (analyticAt_inv (hdiag_ne Y hY)).comp (hdiag Y (mem_univ _))

set_option maxHeartbeats 1000000 in
private lemma formalTransformRHS_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hroom : IsOpen (formalRoom S ρ₀ η₀)) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hηS : η₀ ≤ S.parameterRadius) {j : ℕ}
    (hT : ∀ i ≤ j, AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ => formalTransform S i p.1 p.2)
      (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)))
    (hSlope : ∀ k, AnalyticOnNhd ℂ (formalSlope S k) (formalRoom S ρ₀ η₀)) :
    AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ =>
        formalTransformRHS S (formalTransform S) j p.1 p.2)
      (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)) := by
  let D : Set (FormalPoint S × ℂ) :=
    formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)
  have hD : IsOpen D := hroom.prod isOpen_ball
  have hforcing := formalTransformForcing_analytic S hroom hρS hηS hT
  have hEuler := formalTransformEulerParam_analytic S hD (hT j le_rfl)
  have hderiv : ∀ k ≤ j, AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ => deriv (fun u => formalTransform S k p.1 u) p.2) D := by
    intro k hk
    exact formalTransformFiberDeriv_analytic S hD (hT k hk)
  have hsumEq : (fun p : FormalPoint S × ℂ =>
      ∑ k ∈ Finset.range (j + 1), formalSlope S (j - k) p.1 *
        (p.2 * deriv (fun u => formalTransform S k p.1 u) p.2)) =
      ∑ k ∈ Finset.range (j + 1), fun p : FormalPoint S × ℂ =>
        formalSlope S (j - k) p.1 *
          (p.2 * deriv (fun u => formalTransform S k p.1 u) p.2) := by
    funext p
    simp
  have hsum : AnalyticOnNhd ℂ
      (fun p : FormalPoint S × ℂ =>
        ∑ k ∈ Finset.range (j + 1), formalSlope S (j - k) p.1 *
          (p.2 * deriv (fun u => formalTransform S k p.1 u) p.2)) D := by
    intro p hp
    rw [hsumEq]
    apply Finset.analyticAt_sum (Finset.range (j + 1))
    intro k hk
    have hk' : k ≤ j := by
      have := Finset.mem_range.mp hk
      omega
    have hslope : AnalyticAt ℂ (fun q : FormalPoint S × ℂ =>
        formalSlope S (j - k) q.1) p :=
      (hSlope (j - k) p.1 hp.1).comp analyticAt_fst
    have hderivAt := hderiv k hk' p hp
    have hu : AnalyticAt ℂ (fun q : FormalPoint S × ℂ => q.2) p := analyticAt_snd
    exact hslope.mul (hu.mul hderivAt)
  have hinvdiag := formalTransformDiagonal_inv_analytic
    (S := S) (ρ₀ := ρ₀) (η₀ := η₀) hρ1
  intro p hp
  have hforcingAt := hforcing p hp
  have hEulerAt := hEuler p hp
  have hTAt := hT j le_rfl p hp
  have hmult : AnalyticAt ℂ
      (fun q => (j : ℂ) * formalTransform S j q.1 q.2) p :=
    analyticAt_const.mul hTAt
  have hsumAt := hsum p hp
  have hRHSdef : (fun q : FormalPoint S × ℂ =>
      formalTransformRHS S (formalTransform S) j q.1 q.2) = (fun q =>
    formalForcing S
        (fun Y' h => formalTransformTrunc (formalTransform S) j Y' q.2 h) j q.1 -
      (formalEuler S (fun Y' => formalTransform S j Y' q.2) q.1 -
        (j : ℂ) * formalTransform S j q.1 q.2) -
      ∑ k ∈ Finset.range (j + 1), formalSlope S (j - k) q.1 *
        (q.2 * deriv (formalTransform S k q.1) q.2)) := by
    funext q
    rfl
  rw [hRHSdef]
  exact (hforcingAt.sub (hEulerAt.sub hmult)).sub hsumAt

/- Proof sketch. Strong induction on `j` (`formalTransform_zero`, `formalTransform_succ`).
`T̂_0 = u`. For the step, on `formalRoom S ρ₀ η₀ ×ˢ ball 0 (stateRadius / 4)` (open, as
`formal_graph_analytic` shows for the room):
- forcing: `(Y, u, h) ↦ formalField S Y (∑_{i ≤ j} T̂_i Y u h ^ i)` is jointly analytic near
  `h = 0` (at `h = 0` the state is `u`, `‖u‖ < stateRadius / 4`; the field is analytic by
  `S.field.analytic` and `S.larger_room`), so its `h`-Taylor coefficients at `0` are analytic in
  `(Y, u)` (`param_taylor` with parameters `(Y, u)` on a small product neighborhood);
- `formalEuler S (fun Y' => T̂_j Y' u) Y` is a finite sum of products of polynomial factors
  with partial `fderiv`s of a jointly analytic function (`AnalyticOnNhd.fderiv`, evaluated on
  a constant vector);
- `u * deriv (T̂_k Y) u` similarly; `formalSlope` by `formal_slope_analytic`;
- the inverse diagonal is analytic as `1 + Z ≠ 0` (`‖Z‖ < 1 / 2`);
- `fiberInv` by `fiberInv_analytic`. -/
/-- The formal fiber coefficients and the right sides of their recursion are
jointly analytic in the formal arguments and the fiber coordinate on the
formal room and a quarter of the state disk. -/
theorem formal_transform_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∀ j, AnalyticOnNhd ℂ (fun p : FormalPoint S × ℂ => formalTransform S j p.1 p.2)
        (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)) ∧
      AnalyticOnNhd ℂ
        (fun p : FormalPoint S × ℂ => formalTransformRHS S (formalTransform S) j p.1 p.2)
        (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)) := by
  let D : Set (FormalPoint S × ℂ) :=
    formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)
  have hroom : IsOpen (formalRoom S ρ₀ η₀) :=
    (formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS).1
  have hSlope : ∀ k, AnalyticOnNhd ℂ (formalSlope S k) (formalRoom S ρ₀ η₀) :=
    formal_slope_analytic S hρ₀ hρS hρ1 hη₀ hηS
  have hstate : ∀ j,
      AnalyticOnNhd ℂ (fun p : FormalPoint S × ℂ => formalTransform S j p.1 p.2) D ∧
      AnalyticOnNhd ℂ
        (fun p : FormalPoint S × ℂ => formalTransformRHS S (formalTransform S) j p.1 p.2)
        D := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        have hTj : AnalyticOnNhd ℂ
            (fun p : FormalPoint S × ℂ => formalTransform S j p.1 p.2) D := by
          cases j with
          | zero =>
              intro p hp
              have hzero :
                  (fun q : FormalPoint S × ℂ => formalTransform S 0 q.1 q.2) =
                    (fun q => q.2) := by
                funext q
                exact formalTransform_zero S q.1 q.2
              rw [hzero]
              exact analyticAt_snd
          | succ k =>
              have hprev := (ih k (by omega)).2
              let F : FormalPoint S → ℂ → ℂ := fun Y u =>
                formalTransformRHS S (formalTransform S) k Y u
              have hFiber : AnalyticOnNhd ℂ
                  (fun p : FormalPoint S × ℂ => fiberInv (F p.1) p.2) D := by
                simpa [D, F] using
                  (fiberInv_analytic (E := FormalPoint S) hroom
                    (ρ := S.stateRadius / 4) (F := F) (by simpa [D, F] using hprev))
              have hdiag := formalTransformDiagonal_inv_analytic
                (S := S) (ρ₀ := ρ₀) (η₀ := η₀) hρ1
              have hdiagJoint : AnalyticOnNhd ℂ
                  (fun p : FormalPoint S × ℂ => (formalDiagonal S p.1)⁻¹) D := by
                intro p hp
                exact (hdiag p.1 hp.1).comp analyticAt_fst
              have hfun :
                  (fun p : FormalPoint S × ℂ => formalTransform S (k + 1) p.1 p.2) =
                  (fun p => (formalDiagonal S p.1)⁻¹ * fiberInv (F p.1) p.2) := by
                funext p
                exact formalTransform_succ S k p.1 p.2
              rw [hfun]
              intro p hp
              exact (hdiagJoint p hp).mul (hFiber p hp)
        have hTle : ∀ i ≤ j, AnalyticOnNhd ℂ
            (fun p : FormalPoint S × ℂ => formalTransform S i p.1 p.2) D := by
          intro i hi
          by_cases hEq : i = j
          · subst i
            exact hTj
          · exact (ih i (lt_of_le_of_ne hi hEq)).1
        have hRHSj := formalTransformRHS_analytic S hroom hρS hρ1 hηS hTle hSlope
        exact ⟨hTj, hRHSj⟩
  exact hstate

end Hilbert16.AdditiveA
