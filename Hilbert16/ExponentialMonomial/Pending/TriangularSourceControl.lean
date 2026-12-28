import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceSmooth
import Hilbert16.ExponentialMonomial.Pending.SourceControlBinary
import Hilbert16.ExponentialMonomial.Pending.SourceControlExponential
import Hilbert16.ExponentialMonomial.Pending.SourceControlLists
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaValue
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
import Hilbert16.ExponentialMonomial.SourceFormulaControl
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual scale control of the finite triangular source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Filter
open scoped Topology

private theorem triangularLogPlusNorm_le_of_norm_le_exp {z : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hz : ‖z‖ ≤ Real.exp B) : logPlusNorm z ≤ B := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hB) hz

private theorem triangularFormulaEnvelope_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {G G' : ℝ} (hGG' : G ≤ G')
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {f : PacketFormula C}
    (h : formulaSourceEnvelope v x word G f) :
    formulaSourceEnvelope v x word G' f := by
  induction f with
  | constant _ => simp only [formulaSourceEnvelope] at h ⊢
  | coordinate _ => simp only [formulaSourceEnvelope] at h ⊢
  | atom _ => simp only [formulaSourceEnvelope] at h ⊢
  | inv _ _ => simp only [formulaSourceEnvelope] at h ⊢
  | differentiate _ _ _ => simp only [formulaSourceEnvelope] at h ⊢
  | add f g ihf ihg =>
      simp only [formulaSourceEnvelope] at h ⊢
      exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg =>
      simp only [formulaSourceEnvelope] at h ⊢
      exact ⟨ihf h.1, ihg h.2.1, fun u hu => (h.2.2.1 u hu).trans hGG',
        fun u hu => (h.2.2.2 u hu).trans hGG'⟩
  | exp f ih =>
      simp only [formulaSourceEnvelope] at h ⊢
      exact ⟨ih h.1, fun u hu => (h.2.1 u hu).trans hGG', h.2.2.trans hGG'⟩

private theorem triangularSourceControl_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {f : PacketFormula C}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {G G' : ℝ} (hGG' : G ≤ G')
    (h : sourceFormulaControl f v x word G) : sourceFormulaControl f v x word G' := by
  refine ⟨?_, triangularFormulaEnvelope_mono hGG' h.2⟩
  exact fun u hu => (h.1 u hu).trans hGG'

private def triangularScaleJetControlConst {m k : ℕ} (F : FlagSignature m k)
    (N : ℕ) : ℝ :=
  ((2 * (N + 1)) ^ m : ℕ) * (Real.log (scaleJetConst F N) + 1)

private theorem one_le_triangularScaleJetControlConst {m k : ℕ}
    (F : FlagSignature m k) (N : ℕ) :
    1 ≤ triangularScaleJetControlConst F N := by
  unfold triangularScaleJetControlConst
  have hκ := one_le_scaleJetConst F N
  have hlog : 0 ≤ Real.log (scaleJetConst F N) := Real.log_nonneg hκ
  have hpow : (1 : ℝ) ≤ ((2 * (N + 1)) ^ m : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hfactor : (1 : ℝ) ≤ Real.log (scaleJetConst F N) + 1 := by linarith
  exact one_le_mul_of_one_le_of_one_le hpow hfactor

private theorem triangularSourceScaleFormula_subJetLogBound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m)
    (N : ℕ) (K : ℝ) (hK : triangularScaleJetControlConst F N ≤ K)
    (S : CurrentRoom C sign band) (U : Set (ComplexSpace (n + k)))
    (hU : IsOpen U) (hUS : U ⊆ S.domain)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hbackground : ∀ l : Fin m, Set.EqOn (v (.background sign band l))
      ((C.background sign band l).value (S.background l)) U)
    (x : ComplexSpace (n + k)) (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word.length ≤ N)
    (G Y : ℝ) (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hbg : ∀ l : Fin m,
      formulaSubJetLogBound (.atom (.background sign band l)) v x word G)
    (hscale : ∀ l : Fin m, band ≤ l → logPlusNorm (S.scaleValue l x) ≤ Y)
    (depth : ℕ) (l : Fin m) (hband : band ≤ l) (hdepth : m - l.val ≤ depth) :
    formulaSubJetLogBound (triangularSourceScaleFormula C sign band depth l)
      v x word (K * (G + Y + 1)) := by
  have hxS : x ∈ S.domain := hUS hx
  have hBgSub : ∀ i : Fin m, band ≤ i →
      SubJetBound (fun y => (C.background sign band i).value (S.background i) y)
        x word (Real.exp G) := by
    intro i hi u hu
    have hv : logPlusNorm (complexIndependentJet u
        ((.atom (.background sign band i) : PacketFormula C).eval v) x) ≤ G := hbg i u hu
    have hnorm := norm_le_exp_of_logPlusNorm hv
    have heq : (fun y => v (.background sign band i) y) =ᶠ[𝓝 x]
        (fun y => (C.background sign band i).value (S.background i) y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hbackground i hy
    simpa only [PacketFormula.eval] using
      (SubJetBound.congr_nhds heq (fun w hw => norm_le_exp_of_logPlusNorm (hbg i w hw))) u hu
  have hScaleVal : ∀ i : Fin m, band ≤ i →
      ‖S.scaleValue i x‖ ≤ Real.exp Y := by
    intro i hi
    exact norm_le_exp_of_logPlusNorm (hscale i hi)
  have hScaleJet := currentRoom_scale_subJetBound S hxS word
    (Real.one_le_exp hG) (Real.one_le_exp hY) band hBgSub hScaleVal l hband
  have hκw : scaleJetConst F word.length ≤ scaleJetConst F N := by
    unfold scaleJetConst
    have hfact : (word.length.factorial : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hw
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hw
    have hcoeff : 0 ≤ 1 + ∑ i, ∑ q, |F.coefficient i q| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpow hcoeff]
  have hq : 2 * (word.length + 1) ≤ 2 * (N + 1) := by omega
  have hexp : (2 * (word.length + 1)) ^ (m - l.val) ≤ (2 * (N + 1)) ^ m := by
    calc
      (2 * (word.length + 1)) ^ (m - l.val) ≤ (2 * (N + 1)) ^ (m - l.val) :=
        Nat.pow_le_pow_left hq _
      _ ≤ (2 * (N + 1)) ^ m :=
        Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hκ1 := one_le_scaleJetConst F N
  have hκpos : 0 < scaleJetConst F N := lt_of_lt_of_le zero_lt_one hκ1
  have hlogκ : 0 ≤ Real.log (scaleJetConst F N) := Real.log_nonneg hκ1
  have hsum : 0 ≤ G + Y := by linarith
  have hlinear : Real.log (scaleJetConst F N) + G + Y ≤
      (Real.log (scaleJetConst F N) + 1) * (G + Y + 1) := by
    nlinarith [mul_nonneg hlogκ hsum]
  have hbase : scaleJetConst F N * Real.exp G * Real.exp Y =
      Real.exp (Real.log (scaleJetConst F N) + G + Y) := by
    calc
      scaleJetConst F N * Real.exp G * Real.exp Y =
          Real.exp (Real.log (scaleJetConst F N)) * Real.exp G * Real.exp Y := by
            rw [Real.exp_log hκpos]
      _ = Real.exp (Real.log (scaleJetConst F N) + G + Y) := by
            rw [← Real.exp_add, ← Real.exp_add]
  have hbound :
      (scaleJetConst F word.length * Real.exp G * Real.exp Y) ^
          ((2 * (word.length + 1)) ^ (m - l.val)) ≤
        Real.exp (triangularScaleJetControlConst F N * (G + Y + 1)) := by
    have hbasew1 : 1 ≤ scaleJetConst F word.length * Real.exp G * Real.exp Y := by
      have hkw1 : 1 ≤ scaleJetConst F word.length := one_le_scaleJetConst F word.length
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hkw1 (Real.one_le_exp hG)) (Real.one_le_exp hY)
    have hbasew : scaleJetConst F word.length * Real.exp G * Real.exp Y ≤
        scaleJetConst F N * Real.exp G * Real.exp Y := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hκw (Real.exp_nonneg G)) (Real.exp_nonneg Y)
    have hbaseN1 : 1 ≤ scaleJetConst F N * Real.exp G * Real.exp Y :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hκ1 (Real.one_le_exp hG)) (Real.one_le_exp hY)
    have hpow : (scaleJetConst F word.length * Real.exp G * Real.exp Y) ^
        ((2 * (word.length + 1)) ^ (m - l.val)) ≤
        (scaleJetConst F N * Real.exp G * Real.exp Y) ^ ((2 * (N + 1)) ^ m) := by
      calc
        _ ≤ (scaleJetConst F N * Real.exp G * Real.exp Y) ^
            ((2 * (word.length + 1)) ^ (m - l.val)) :=
          pow_le_pow_left₀ (by positivity) hbasew _
        _ ≤ (scaleJetConst F N * Real.exp G * Real.exp Y) ^ ((2 * (N + 1)) ^ m) :=
          pow_le_pow_right₀ hbaseN1 hexp
    calc
      _ ≤ (scaleJetConst F N * Real.exp G * Real.exp Y) ^ ((2 * (N + 1)) ^ m) := hpow
      _ = Real.exp ((((2 * (N + 1)) ^ m : ℕ) : ℝ) *
          (Real.log (scaleJetConst F N) + G + Y)) := by
            rw [hbase, ← Real.exp_nat_mul]
      _ ≤ Real.exp (triangularScaleJetControlConst F N * (G + Y + 1)) := by
            apply Real.exp_le_exp.mpr
            unfold triangularScaleJetControlConst
            have hcast : (((2 * (N + 1)) ^ m : ℕ) : ℝ) = (2 * (N + 1)) ^ m := by
              norm_num
            rw [hcast]
            have hscaled := mul_le_mul_of_nonneg_left hlinear
              (Nat.cast_nonneg ((2 * (N + 1)) ^ m))
            nlinarith
  have hKpos : 0 ≤ K :=
    le_trans (le_trans zero_le_one (one_le_triangularScaleJetControlConst F N)) hK
  have hKbound : triangularScaleJetControlConst F N * (G + Y + 1) ≤ K * (G + Y + 1) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hActual : SubJetBound (S.scaleValue l) x word
      (Real.exp (K * (G + Y + 1))) := by
    refine hScaleJet.mono ?_
    exact (hbound.trans (Real.exp_le_exp.mpr hKbound))
  have hEqOn : Set.EqOn
      ((triangularSourceScaleFormula C sign band depth l).eval v)
      (S.scaleValue l) U := by
    intro y hy
    exact triangularSourceScaleFormula_value S v y (hUS hy)
      (fun q => hbackground q hy) depth l hdepth
  have hEq : ((triangularSourceScaleFormula C sign band depth l).eval v) =ᶠ[𝓝 x]
      S.scaleValue l := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEqOn hy
  intro u hu
  have hjet := complexIndependentJet_eventuallyEq hEq u
  rw [hjet.self_of_nhds]
  exact triangularLogPlusNorm_le_of_norm_le_exp (by nlinarith [hKpos, hG, hY])
    (hActual u hu)

private theorem triangularLogPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left 1 ‖z‖)

private def triangularCoefficientControlConst {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  1 + ∑ i : Fin m, ∑ q : Fin m, logPlusNorm (F.coefficient i q : ℂ)

private theorem one_le_triangularCoefficientControlConst {m k : ℕ}
    (F : FlagSignature m k) : 1 ≤ triangularCoefficientControlConst F := by
  unfold triangularCoefficientControlConst
  have hsum : 0 ≤ ∑ i : Fin m, ∑ q : Fin m, logPlusNorm (F.coefficient i q : ℂ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => triangularLogPlusNorm_nonneg _
  linarith

private theorem triangularCoefficientControlConst_bound {m k : ℕ}
    (F : FlagSignature m k) (i q : Fin m) :
    logPlusNorm (F.coefficient i q : ℂ) ≤ triangularCoefficientControlConst F := by
  have hq : logPlusNorm (F.coefficient i q : ℂ) ≤
      ∑ j : Fin m, logPlusNorm (F.coefficient i j : ℂ) :=
    Finset.single_le_sum
      (fun j _ => triangularLogPlusNorm_nonneg (F.coefficient i j : ℂ)) (Finset.mem_univ q)
  have hi : (∑ j : Fin m, logPlusNorm (F.coefficient i j : ℂ)) ≤
      ∑ j : Fin m, ∑ q : Fin m, logPlusNorm (F.coefficient j q : ℂ) :=
    Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg fun q _ =>
        triangularLogPlusNorm_nonneg (F.coefficient j q : ℂ))
      (Finset.mem_univ i)
  unfold triangularCoefficientControlConst
  linarith

private theorem triangularFormulaConstant_control
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (n + k)} {word : List (ComplexDerivativeSlot (n + k))}
    {c : ℂ} {H : ℝ} (hH : 0 ≤ H) (hc : logPlusNorm c ≤ H) :
    sourceFormulaControl (.constant c) v x word H := by
  have hnorm := norm_le_exp_of_logPlusNorm hc
  have hjet := subJetBound_const c x word
  refine ⟨?_, by simp [formulaSourceEnvelope]⟩
  intro u hu
  exact triangularLogPlusNorm_le_of_norm_le_exp hH ((hjet u hu).trans hnorm)

private theorem triangularFormulaAtom_control
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {a : PacketAtom C}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {G H : ℝ} (hGH : G ≤ H)
    (h : formulaSubJetLogBound (.atom a) v x word G) :
    sourceFormulaControl (.atom a) v x word H := by
  refine ⟨fun u hu => (h u hu).trans hGH, ?_⟩
  simp [formulaSourceEnvelope]

private theorem triangularFormulaSum_smooth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))} (fs : List (PacketFormula C))
    (hsm : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.sum fs).eval v) U := by
  induction fs with
  | nil =>
    simpa [PacketFormula.sum, PacketFormula.eval] using
      (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun _ : ComplexSpace (n + k) => (0 : ℂ)) U)
  | cons f fs ih =>
    have htail : ∀ g ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (g.eval v) U :=
      fun g hg => hsm g (List.mem_cons_of_mem _ hg)
    simpa [PacketFormula.sum, PacketFormula.eval] using
      (hsm f List.mem_cons_self).add (ih htail)

private theorem triangularSourceScaleFormula_smooth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m)
    (S : CurrentRoom C sign band) (U : Set (ComplexSpace (n + k)))
    (hU : IsOpen U) (hUS : U ⊆ S.domain)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hbackground : ∀ l : Fin m, Set.EqOn (v (.background sign band l))
      ((C.background sign band l).value (S.background l)) U)
    (depth : ℕ) (l : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((triangularSourceScaleFormula C sign band depth l).eval v) U := by
  have hatom : ∀ q : Fin m,
      ContDiffOn ℝ (⊤ : ℕ∞) (v (.background sign band q)) U := by
    intro q
    have hactual := ((C.background sign band q).smooth (S.background q)).mono
      (fun y hy => ((S.mem_domain y).mp (hUS hy)).2 q)
    exact (contDiffOn_congr (hbackground q)).2 hactual
  have hscope := triangularSourceScaleFormula_scope C sign band depth l
  exact formulaSourceSmooth (triangularSourceScaleFormula C sign band depth l) v hscope.1
    (fun a ha => by
      obtain ⟨q, hq, rfl⟩ := hscope.2 a ha
      exact hatom q)

private def triangularRecursiveControlConst (Kbase Kbinary Kexp Klist : ℝ) : ℕ → ℝ
  | 0 => Kbase
  | d + 1 => Kbase + Kexp *
      (8 * Kbinary ^ 2 * Klist * triangularRecursiveControlConst Kbase Kbinary Kexp Klist d + 1)

private theorem triangularRecursiveControlConst_ge_base
    {Kbase Kbinary Kexp Klist : ℝ} (hbase : 1 ≤ Kbase)
    (hbinary : 1 ≤ Kbinary) (hexp : 1 ≤ Kexp) (hlist : 1 ≤ Klist) :
    ∀ d, Kbase ≤ triangularRecursiveControlConst Kbase Kbinary Kexp Klist d := by
  intro d
  induction d with
  | zero => simp [triangularRecursiveControlConst]
  | succ d ih =>
      rw [triangularRecursiveControlConst]
      have hfactor : 0 ≤ 8 * Kbinary ^ 2 * Klist *
          triangularRecursiveControlConst Kbase Kbinary Kexp Klist d + 1 := by
        have hprev : 0 ≤ triangularRecursiveControlConst Kbase Kbinary Kexp Klist d :=
          le_trans (le_trans zero_le_one hbase) ih
        positivity
      exact le_add_of_nonneg_right (mul_nonneg (le_trans zero_le_one hexp) hfactor)

/-- Induct on depth uniformly over the retained nodes and requested words.
The open comparison set keeps the original current-room backgrounds, hence
the scale formula has its actual scale value by the sufficient-depth value
identity. Its jets agree locally with the original scale jets, bounded by
currentRoom_scale_subJetBound. Compose the finite linear exponent and its
source envelope with the binary/list rules; the exponential rule uses the
ACTUAL scale-value bound Y. Constants depend only on the fixed finite stack
and derivative length, not on the room, point or valuation.
Source: 02-flags.tex:33–49; 04-calculus.tex:315–367,407–452. -/
theorem triangularSourceScaleFormula_control {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (N depth : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (S : CurrentRoom C sign band) (U : Set (ComplexSpace (n + k))), IsOpen U →
      U ⊆ S.domain → ∀ (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      (∀ l : Fin m, Set.EqOn (v (.background sign band l))
        ((C.background sign band l).value (S.background l)) U) →
      ∀ (x : ComplexSpace (n + k)), x ∈ U →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (G Y : ℝ), 0 ≤ G → 0 ≤ Y →
      (∀ l : Fin m, formulaSubJetLogBound (.atom (.background sign band l)) v x word G) →
      (∀ l : Fin m, band ≤ l → logPlusNorm (S.scaleValue l x) ≤ Y) →
      ∀ l : Fin m, band ≤ l → m - l.val ≤ depth →
        sourceFormulaControl (triangularSourceScaleFormula C sign band depth l) v x word
          (K * (G + Y + 1)) := by
  classical
  obtain ⟨Kbinary, hbinary, hbinaryControl⟩ := sourceFormulaControl_binary (C := C) N
  obtain ⟨Kexp, hexp, hexpControl⟩ := sourceFormulaControl_exp (C := C) N
  obtain ⟨Klist, hlist, hlistControl⟩ := sourceFormulaControl_lists (C := C) N m
  let Kbase := max (triangularScaleJetControlConst F N)
    (triangularCoefficientControlConst F)
  have hbase : 1 ≤ Kbase := by
    exact le_trans (one_le_triangularScaleJetControlConst F N) (le_max_left _ _)
  have hbaseJet : triangularScaleJetControlConst F N ≤ Kbase := le_max_left _ _
  have hbaseCoeff : triangularCoefficientControlConst F ≤ Kbase := le_max_right _ _
  have hcoeff : ∀ i q : Fin m,
      logPlusNorm (F.coefficient i q : ℂ) ≤ Kbase := by
    intro i q
    exact (triangularCoefficientControlConst_bound F i q).trans hbaseCoeff
  let controlConst := triangularRecursiveControlConst Kbase Kbinary Kexp Klist
  have hcontrolConst : ∀ d, Kbase ≤ controlConst d :=
    triangularRecursiveControlConst_ge_base hbase hbinary hexp hlist
  refine ⟨controlConst depth, ?_, ?_⟩
  · exact le_trans hbase (hcontrolConst depth)
  · intro S U hU hUS v hbackground x hx word hw G Y hG hY hbg hscale
    let t := G + Y + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith
    have ht0 : 0 ≤ t := le_trans zero_le_one ht1
    have hBackgroundSmooth : ∀ l : Fin m,
        ContDiffOn ℝ (⊤ : ℕ∞) (v (.background sign band l)) U := by
      intro l
      have hactual := ((C.background sign band l).smooth (S.background l)).mono
        (fun y hy => ((S.mem_domain y).mp (hUS hy)).2 l)
      exact (contDiffOn_congr (hbackground l)).2 hactual
    have hdepthControl : ∀ d, ∀ l : Fin m, band ≤ l → m - l.val ≤ d →
        sourceFormulaControl (triangularSourceScaleFormula C sign band d l) v x word
          (controlConst d * t) := by
      intro d
      induction d with
      | zero =>
          intro l _ hdepth
          have hlm := l.isLt
          omega
      | succ d ih =>
          intro l hband hdepth
          rw [triangularSourceScaleFormula]
          by_cases hfree : l ∈ Set.range F.freeNode
          · simp only [dite_eq_left hfree]
            have hjet := triangularSourceScaleFormula_subJetLogBound sign band N
              (controlConst (d + 1))
              (le_trans hbaseJet (hcontrolConst (d + 1)))
              S U hU hUS v hbackground x hx word hw G Y hG hY hbg hscale
              (d + 1) l hband hdepth
            exact ⟨by simpa [triangularSourceScaleFormula, hfree, t] using hjet,
              by simp [formulaSourceEnvelope]⟩
          · simp only [dite_eq_right hfree]
            let fs : List (PacketFormula C) := (List.finRange m).filterMap fun q =>
              if l < q then
                some (.mul (.constant (F.coefficient l q : ℂ))
                  (triangularSourceScaleFormula C sign band d q))
              else none
            have hKd : Kbase ≤ controlConst d := hcontrolConst d
            have hKd1 : 1 ≤ controlConst d := le_trans hbase hKd
            have hChildBound : 0 ≤ controlConst d * t := mul_nonneg
              (le_trans zero_le_one hKd1) ht0
            have hChildControl : ∀ q : Fin m, l < q →
                sourceFormulaControl (triangularSourceScaleFormula C sign band d q)
                  v x word (controlConst d * t) := by
              intro q hlq
              have hqdepth : m - q.val ≤ d := by omega
              exact ih q (hband.trans hlq.le) hqdepth
            have hChildSmooth : ∀ q : Fin m, l < q →
                ContDiffOn ℝ (⊤ : ℕ∞)
                  ((triangularSourceScaleFormula C sign band d q).eval v) U := by
              intro q _
              exact triangularSourceScaleFormula_smooth sign band S U hU hUS v
                hbackground d q
            have hCoeffControl : ∀ q : Fin m,
                sourceFormulaControl (.constant (F.coefficient l q : ℂ)) v x word
                  (controlConst d * t) := by
              intro q
              apply triangularFormulaConstant_control hChildBound
              calc
                logPlusNorm (F.coefficient l q : ℂ) ≤ Kbase := hcoeff l q
                _ ≤ controlConst d := hKd
                _ ≤ controlConst d * t := by
                  exact le_mul_of_one_le_right (le_trans zero_le_one hKd1) ht1
            have hTermBound : 0 ≤ 2 * Kbinary * controlConst d * t := by positivity
            have hTermSmooth : ∀ f ∈ fs,
                ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U := by
              intro f hf
              obtain ⟨q, hq, hmap⟩ := List.mem_filterMap.mp hf
              by_cases hlq : l < q
              · simp only [hlq, ite_true, Option.some.injEq] at hmap
                subst f
                simpa only [PacketFormula.eval] using
                  (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
                    (fun _ : ComplexSpace (n + k) => (F.coefficient l q : ℂ)) U).mul
                    (hChildSmooth q hlq)
              · simp [hlq] at hmap
            have hTermControl : ∀ f ∈ fs,
                sourceFormulaControl f v x word (2 * Kbinary * controlConst d * t) := by
              intro f hf
              obtain ⟨q, hq, hmap⟩ := List.mem_filterMap.mp hf
              by_cases hlq : l < q
              · simp only [hlq, ite_true, Option.some.injEq] at hmap
                subst f
                have hchild := hChildControl q hlq
                have hcoeff' := hCoeffControl q
                have hcoeffSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
                    ((.constant (F.coefficient l q : ℂ) : PacketFormula C).eval v) U := by
                  simpa only [PacketFormula.eval] using
                    (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
                      (fun _ : ComplexSpace (n + k) => (F.coefficient l q : ℂ)) U)
                have hterm := (hbinaryControl
                  (.constant (F.coefficient l q : ℂ))
                  (triangularSourceScaleFormula C sign band d q) v U hU hcoeffSmooth
                  (hChildSmooth q hlq) x hx word hw (controlConst d * t)
                  hChildBound hcoeff' hchild).2
                have habsorb : Kbinary * (controlConst d * t + 1) ≤
                    2 * Kbinary * controlConst d * t := by
                  have hone : 1 ≤ controlConst d * t :=
                    one_le_mul_of_one_le_of_one_le hKd1 ht1
                  have hKnonneg : 0 ≤ Kbinary := le_trans zero_le_one hbinary
                  calc
                    Kbinary * (controlConst d * t + 1) ≤
                        Kbinary * (2 * (controlConst d * t)) :=
                          mul_le_mul_of_nonneg_left (by linarith) hKnonneg
                    _ = 2 * Kbinary * controlConst d * t := by ring
                exact triangularSourceControl_mono habsorb hterm
              · simp [hlq] at hmap
            have hlenfs : fs.length ≤ m := by
              dsimp [fs]
              calc
                _ ≤ (List.finRange m).length := List.length_filterMap_le _ _
                _ = m := by simp
            have hTermBound' : 0 ≤ 2 * Kbinary * controlConst d * t := hTermBound
            have hlistRaw := hlistControl fs hlenfs v U hU hTermSmooth x hx word hw
              (2 * Kbinary * controlConst d * t) hTermBound' hTermControl
            have hsumAbsorb : Klist * (2 * Kbinary * controlConst d * t + 1) ≤
                4 * Klist * Kbinary * controlConst d * t := by
              have hone₀ : 1 ≤ controlConst d * t :=
                one_le_mul_of_one_le_of_one_le hKd1 ht1
              have hone₁ : controlConst d * t ≤ Kbinary * (controlConst d * t) :=
                le_mul_of_one_le_left (le_trans zero_le_one hone₀) hbinary
              have hone : 1 ≤ 2 * Kbinary * controlConst d * t := by
                have hnonneg : 0 ≤ Kbinary * (controlConst d * t) :=
                  mul_nonneg (le_trans zero_le_one hbinary) (by positivity)
                calc
                  1 ≤ controlConst d * t := hone₀
                  _ ≤ Kbinary * (controlConst d * t) := hone₁
                  _ ≤ 2 * Kbinary * (controlConst d * t) := by nlinarith
                  _ = 2 * Kbinary * controlConst d * t := by ring
              have hKnonneg : 0 ≤ Klist := le_trans zero_le_one hlist
              calc
                Klist * (2 * Kbinary * controlConst d * t + 1) ≤
                    Klist * (2 * (2 * Kbinary * controlConst d * t)) :=
                      mul_le_mul_of_nonneg_left (by linarith) hKnonneg
                _ = 4 * Klist * Kbinary * controlConst d * t := by ring
            have hsumControl := triangularSourceControl_mono hsumAbsorb hlistRaw.1
            have hsumSmooth := triangularFormulaSum_smooth v fs hTermSmooth
            have hsumBound : 0 ≤ 4 * Klist * Kbinary * controlConst d * t := by positivity
            have hKdT1 : 1 ≤ controlConst d * t :=
              one_le_mul_of_one_le_of_one_le hKd1 ht1
            have hlistBinary1 : 1 ≤ Klist * Kbinary :=
              one_le_mul_of_one_le_of_one_le hlist hbinary
            have hsumCoeff1 : 1 ≤ 4 * Klist * Kbinary := by
              have hprod0 : 0 ≤ Klist * Kbinary := by positivity
              nlinarith
            have hsumOne : 1 ≤ 4 * Klist * Kbinary * controlConst d * t := by
              calc
                1 ≤ (4 * Klist * Kbinary) * (controlConst d * t) :=
                  one_le_mul_of_one_le_of_one_le hsumCoeff1 hKdT1
                _ = 4 * Klist * Kbinary * controlConst d * t := by ring
            have hAtomBound : G ≤ 4 * Klist * Kbinary * controlConst d * t := by
              calc
                G ≤ t := by dsimp [t]; linarith
                _ ≤ 4 * Klist * Kbinary * controlConst d * t := by
                  calc
                    t ≤ controlConst d * t := le_mul_of_one_le_left ht0 hKd1
                    _ ≤ (4 * Klist * Kbinary) * (controlConst d * t) :=
                      le_mul_of_one_le_left (by positivity) hsumCoeff1
                    _ = 4 * Klist * Kbinary * controlConst d * t := by ring
            have hbackgroundCtrl := triangularFormulaAtom_control hAtomBound (hbg l)
            have hbackgroundSmooth := hBackgroundSmooth l
            have hadd := (hbinaryControl (.sum fs) (.atom (.background sign band l))
              v U hU hsumSmooth hbackgroundSmooth x hx word hw
              (4 * Klist * Kbinary * controlConst d * t) hsumBound hsumControl
              hbackgroundCtrl).1
            have haddAbsorb : Kbinary *
                (4 * Klist * Kbinary * controlConst d * t + 1) ≤
                8 * Kbinary ^ 2 * Klist * controlConst d * t := by
              have hone : 1 ≤ 4 * Klist * Kbinary * controlConst d * t := hsumOne
              have hKnonneg : 0 ≤ Kbinary := le_trans zero_le_one hbinary
              calc
                Kbinary * (4 * Klist * Kbinary * controlConst d * t + 1) ≤
                    Kbinary * (2 * (4 * Klist * Kbinary * controlConst d * t)) :=
                      mul_le_mul_of_nonneg_left (by linarith) hKnonneg
                _ = 8 * Kbinary ^ 2 * Klist * controlConst d * t := by ring
            have haddControl := triangularSourceControl_mono haddAbsorb hadd
            have haddSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
                ((PacketFormula.add (.sum fs) (.atom (.background sign band l))).eval v) U := by
              simpa only [PacketFormula.eval] using hsumSmooth.add hbackgroundSmooth
            have hactualValue :
                Complex.exp ((PacketFormula.add (.sum fs)
                  (.atom (.background sign band l))).eval v x) = S.scaleValue l x := by
              have hvalue := triangularSourceScaleFormula_value S v x (hUS hx)
                (fun q => hbackground q hx) (d + 1) l hdepth
              simpa [triangularSourceScaleFormula, hfree, PacketFormula.eval, fs] using hvalue
            have hexpValue : logPlusNorm (Complex.exp ((PacketFormula.add (.sum fs)
                (.atom (.background sign band l))).eval v x)) ≤ Y := by
              rw [hactualValue]
              exact hscale l hband
            have hexpRaw := hexpControl
              (.add (.sum fs) (.atom (.background sign band l))) v U hU haddSmooth
              x hx word hw (8 * Kbinary ^ 2 * Klist * controlConst d * t) Y
              (le_trans zero_le_one (by nlinarith [hbinary, hlist, hKd1, ht0])) hY
              haddControl hexpValue
            have hnext :
                Kexp * (8 * Kbinary ^ 2 * Klist * controlConst d * t + Y + 1) ≤
                  controlConst (d + 1) * t := by
              have hy1 : Y + 1 ≤ t := by dsimp [t]; linarith
              have hKnonneg : 0 ≤ Kexp := le_trans zero_le_one hexp
              have hfactor : 0 ≤ 8 * Kbinary ^ 2 * Klist * controlConst d + 1 := by
                positivity
              calc
                Kexp * (8 * Kbinary ^ 2 * Klist * controlConst d * t + Y + 1) ≤
                    Kexp * ((8 * Kbinary ^ 2 * Klist * controlConst d + 1) * t) :=
                      mul_le_mul_of_nonneg_left (by nlinarith) hKnonneg
                _ ≤ (Kbase + Kexp *
                    (8 * Kbinary ^ 2 * Klist * controlConst d + 1)) * t := by
                      have hKbase0 : 0 ≤ Kbase := le_trans zero_le_one hbase
                      change Kexp *
                        ((8 * Kbinary ^ 2 * Klist * controlConst d + 1) * t) ≤
                          (Kbase + Kexp *
                            (8 * Kbinary ^ 2 * Klist * controlConst d + 1)) * t
                      nlinarith [mul_nonneg hKbase0 ht0]
            exact triangularSourceControl_mono hnext hexpRaw
    intro l hband hdepth
    exact hdepthControl depth l hband hdepth

end Hilbert16.ExponentialMonomial
