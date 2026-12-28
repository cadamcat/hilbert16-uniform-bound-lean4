import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLabelGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeightedChildren
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PackageProofs.SourceRatios.BandComparisons
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The narrowing past one threshold of a family

On the owning fringe of a band the next band's determination is close to the band's at the next node: the two
backgrounds are within `C exp (-a Re Z_(j,j))` there (`UniformPacketBounds.background_fringe`, `03-separation.tex:124–132`),
the backgrounds are those of the determinations (`PacketEvaluation.background_identity`), and a background difference
moves the next scale by at most `exp (D f_(j+1))` times it (`SourceRatios.exists_band_difference_multiplier`,
`02-flags.tex:735–767`) where the reference logarithms decrease and the flag error is at most one. The entering cost of
the next band is at most linear in the own reference logarithm `f_j`, by the speed of an exceptional entry
(`AngularGeometry.exceptional_large_speed`), the polylogarithmic rates (`AngularGeometry.real_rate_bounds`) and the start
floor of the family. The own scale is at least `exp f_j / (1 + f_j) ^ bufferBound` (`AngularGeometry.retained_buffer`).
So past one threshold in the expressions of a controlled family the closeness plus the entering cost, times `2K`, is at most
`η Re Z_(j,j)` (`PositiveAnalytic.exists_narrowing_threshold`), which is the far condition of the narrowing.
Source: `02-flags.tex:735–767,793–805`; `03-separation.tex:124–132`; `04-calculus.tex:141–158,291–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **A far reference logarithm.** Past one value `f₀ ≥ 1` of a logarithm `f`, every `X ≥ exp f / (1 + f) ^ bb` makes
`exp (D₀ f) C exp (-a X)` at most one and `2K (1 + c₁ + c₂ f)` at most `η X`. -/
theorem exists_far_reference (a D₀ Cb c₁ c₂ Kg η : ℝ) (bb : ℕ) (ha : 0 < a) (hη : 0 < η) (hCb : 0 ≤ Cb)
    (hKg : 0 ≤ Kg) :
    ∃ f₀ : ℝ, 1 ≤ f₀ ∧ ∀ f X : ℝ, f₀ ≤ f → Real.exp f / (1 + f) ^ bb ≤ X →
      Real.exp (D₀ * f) * (Cb * Real.exp (-a * X)) ≤ 1 ∧ 2 * Kg * (1 + (c₁ + c₂ * f)) ≤ η * X := by
  set M : ℝ := (|D₀| + Real.log (Cb + 1)) / a + 2 * Kg * (1 + |c₁| + |c₂|) / η + 1 with hM
  have hlim : Tendsto (fun f : ℝ => Real.exp f / (1 + f) ^ (bb + 1)) atTop atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop (bb + 1)).atTop_div_const
      (show (0 : ℝ) < 2 ^ (bb + 1) by positivity)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with f hf
    have hf0 : 0 < f := by linarith
    have h2 : (1 + f) ^ (bb + 1) ≤ (2 * f) ^ (bb + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [mul_pow] at h2
    rw [div_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos (by linarith) _) (h2.trans_eq (mul_comm _ _))
  obtain ⟨f₁, hf₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop M)
  refine ⟨max f₁ 1, le_max_right _ _, fun f X hf hX => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have hfM : M ≤ Real.exp f / (1 + f) ^ (bb + 1) := hf₁ f ((le_max_left _ _).trans hf)
  have hpos : 0 < 1 + f := by linarith
  have hsplit : Real.exp f / (1 + f) ^ bb = (Real.exp f / (1 + f) ^ (bb + 1)) * (1 + f) := by
    rw [pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne']
  have hg : M * (1 + f) ≤ X :=
    (mul_le_mul_of_nonneg_right hfM hpos.le).trans (hsplit.symm.le.trans hX)
  have hlog : 0 ≤ Real.log (Cb + 1) := Real.log_nonneg (by linarith)
  have hK1 : 0 ≤ 2 * Kg * (1 + |c₁| + |c₂|) / η := by positivity
  have hA1 : 0 ≤ (|D₀| + Real.log (Cb + 1)) / a := by positivity
  constructor
  · have haM : |D₀| + Real.log (Cb + 1) ≤ a * M := by
      have : (|D₀| + Real.log (Cb + 1)) / a ≤ M := by rw [hM]; linarith
      have := (div_le_iff₀ ha).mp this
      linarith
    have haX : a * M * (1 + f) ≤ a * X := by
      have := mul_le_mul_of_nonneg_left hg ha.le
      linarith
    have hD : D₀ * f ≤ |D₀| * f := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hexp : D₀ * f + Real.log (Cb + 1) + -a * X ≤ 0 := by
      have h3 : (|D₀| + Real.log (Cb + 1)) * (1 + f) ≤ a * M * (1 + f) :=
        mul_le_mul_of_nonneg_right haM hpos.le
      nlinarith [abs_nonneg D₀]
    calc Real.exp (D₀ * f) * (Cb * Real.exp (-a * X))
        ≤ Real.exp (D₀ * f) * ((Cb + 1) * Real.exp (-a * X)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (D₀ * f + Real.log (Cb + 1) + -a * X) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
          ring
      _ ≤ 1 := (Real.exp_le_exp.mpr hexp).trans_eq Real.exp_zero
  · have hηM : 2 * Kg * (1 + |c₁| + |c₂|) ≤ η * M := by
      have : 2 * Kg * (1 + |c₁| + |c₂|) / η ≤ M := by rw [hM]; linarith
      have := (div_le_iff₀ hη).mp this
      linarith
    have hlin : 1 + (c₁ + c₂ * f) ≤ (1 + |c₁| + |c₂|) * (1 + f) := by
      have h1 : c₁ ≤ |c₁| := le_abs_self _
      have h2 : c₂ * f ≤ |c₂| * f := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      nlinarith [abs_nonneg c₁, abs_nonneg c₂]
    calc 2 * Kg * (1 + (c₁ + c₂ * f)) ≤ 2 * Kg * ((1 + |c₁| + |c₂|) * (1 + f)) :=
          mul_le_mul_of_nonneg_left hlin (by linarith)
      _ = 2 * Kg * (1 + |c₁| + |c₂|) * (1 + f) := by ring
      _ ≤ η * M * (1 + f) := mul_le_mul_of_nonneg_right hηM hpos.le
      _ = η * (M * (1 + f)) := by ring
      _ ≤ η * X := mul_le_mul_of_nonneg_left hg hη.le

/-- Reference logarithms which decrease along adjacent nodes decrease along all nodes. -/
theorem referenceLog_antitone_of_adjacent (P : FreePath F) (u : ℝ)
    (h : ∀ (i : Fin m) (hi : i.val + 1 < m), P.referenceLog ⟨i.val + 1, hi⟩ u ≤ P.referenceLog i u) :
    Antitone (fun l => P.referenceLog l u) := by
  intro a b hab
  have key : ∀ n (hn : n < m), a.val ≤ n → P.referenceLog ⟨n, hn⟩ u ≤ P.referenceLog a u := by
    intro n hn han
    induction n with
    | zero =>
      have : a = ⟨0, hn⟩ := Fin.ext (by simp only; omega)
      rw [this]
    | succ n ih =>
      rcases Nat.lt_or_ge a.val (n + 1) with h' | h'
      · exact (h ⟨n, by omega⟩ hn).trans (ih (by omega) (by omega))
      · have : a = ⟨n + 1, hn⟩ := Fin.ext (by simp only; omega)
        rw [this]
  exact key b.val b.isLt hab

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- **The narrowing past one threshold of a family.** For a band `j` with a next band, a growth constant `K ≥ 0` and a
rate `η > 0`, past one threshold in the expressions of a controlled family with differentiated bounds, at every point of
the admitted owning fringe `2K` times the closeness of the next band's determination at the next node plus the entering
cost of the next band is at most `η Re Z_(j,j)`. -/
theorem exists_narrowing_threshold (A : ControlledPacketTests F b R ι) {E : ∀ i, PacketEvaluation C (A.test i)}
    (Bd : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {Kg η : ℝ} (hKg : 0 ≤ Kg)
    (hη : 0 < η) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        2 * Kg * (‖((A.test i).geometry.determination sign j).scale ⟨j.val + 1, h⟩ z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ +
            (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩) ≤
          η * (((A.test i).geometry.determination sign j).scale j z).re := by
  classical
  obtain ⟨D₀, hD₀, hdiff⟩ := Hilbert16.PackageProofs.SourceRatios.exists_band_difference_multiplier F
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  set Cc := A.commonBound with hCc
  have hCc0 : 0 < Cc := A.commonBound_positive
  set c₁ : ℝ := Cc + |2 * Real.log Cc + A.startFloor| with hc₁
  set c₂ : ℝ := (A.polylogBound : ℝ) + 1 with hc₂
  have hCb : 0 ≤ Bd.constant := Bd.constant_positive.le
  obtain ⟨f₀, hf₀1, hfar⟩ := exists_far_reference Bd.fringePrecision D₀ Bd.constant c₁ c₂ Kg η A.bufferBound
    Bd.fringePrecision_positive hη hCb hKg
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let s : Fin m := ⟨m - 1, by omega⟩
  let gaps : List (RateExpression m × ℝ) := (List.finRange (m - 1)).map fun t =>
    (RateExpression.add (.logarithm ⟨t.val, by omega⟩) (.mul (.constant (-1)) (.logarithm ⟨t.val + 1, by omega⟩)), 0)
  let H : RateThreshold m :=
    ⟨Bd.threshold.comparisons ++ ((RateExpression.logarithm s, Real.exp U) ::
      (RateExpression.logarithm j, f₀) :: gaps)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact Bd.threshold_expressions e h1
    rcases List.mem_cons.mp h2 with h3 | h3
    · subst h3
      obtain ⟨d, hd, same⟩ := A.logarithm_comparisons s
      exact ⟨d, hd, same.symm⟩
    rcases List.mem_cons.mp h3 with h4 | h4
    · subst h4
      obtain ⟨d, hd, same⟩ := A.logarithm_comparisons j
      exact ⟨d, hd, same.symm⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h4
    obtain ⟨d, hd, same⟩ := A.gap_comparisons ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    exact ⟨d, hd, same.symm⟩
  intro i z hz
  obtain ⟨hzf, hback, ready⟩ := hz
  have hzf' : z ∈ ((A.test i).geometry.room sign j).fringe := hzf
  have hzj : z ∈ ((A.test i).geometry.room sign j).domain :=
    ((A.test i).geometry.room sign j).belowSide_subset_domain
      (((A.test i).geometry.room sign j).fringe_subset_belowSide hzf')
  have hzj1 : z ∈ ((A.test i).geometry.room sign ⟨j.val + 1, h⟩).domain :=
    (A.test i).geometry.fringe_overlap sign j h hzf'
  have rBd : Bd.threshold.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  have rS : Real.exp U ≤ (A.test i).path.referenceLog s z.re :=
    ready _ (List.mem_append_right _ (List.mem_cons_self ..))
  have rJ : f₀ ≤ (A.test i).path.referenceLog j z.re :=
    ready _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have rG : ∀ (t : Fin m) (ht : t.val + 1 < m),
      (A.test i).path.referenceLog ⟨t.val + 1, ht⟩ z.re ≤ (A.test i).path.referenceLog t z.re := by
    intro t ht
    have hmem : (RateExpression.add (.logarithm t) (.mul (.constant (-1)) (.logarithm ⟨t.val + 1, ht⟩)),
        (0 : ℝ)) ∈ H.comparisons := by
      refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
      exact List.mem_map.mpr ⟨⟨t.val, by omega⟩, List.mem_finRange _, rfl⟩
    have := ready _ hmem
    simp only [RateExpression.eval] at this
    linarith
  have horder : Antitone (fun l => (A.test i).path.referenceLog l z.re) :=
    referenceLog_antitone_of_adjacent (A.test i).path z.re rG
  -- the flag error is at most one
  have hstart : (A.test i).path.start < z.re := by
    have := hzj.1
    rw [(A.test i).geometry.common_start sign j] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  have hsmall : (A.test i).path.smallestNode = s := by
    have := (A.test i).path.smallest_last
    exact Fin.ext (by simp only [s]; omega)
  have hU' : U ≤ z.re := by
    have h1 := rS
    rw [← hsmall, (A.test i).path.smallest_log z.re hstart] at h1
    exact Real.exp_le_exp.mp h1
  have herr : (A.test i).geometry.error.value z.re ≤ 1 :=
    ((A.geometry_error_bound i z.re hback).trans (hU z.re hU').le)
  -- the backgrounds are close
  set X := (((A.test i).geometry.determination sign j).scale j z).re with hX
  have hbg : ∀ l, j ≤ l → ‖((A.test i).geometry.determination sign j).background z l -
      ((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤
        Bd.constant * Real.exp (-Bd.fringePrecision * X) := by
    intro l _
    rw [← (E i).background_identity sign j l z hzj, ← (E i).background_identity sign ⟨j.val + 1, h⟩ l z hzj1]
    exact Bd.background_fringe i sign j h l z hzf' rBd
  have hB0 : 0 ≤ Bd.constant * Real.exp (-Bd.fringePrecision * X) := mul_nonneg hCb (Real.exp_pos _).le
  have hjle : j ≤ (⟨j.val + 1, h⟩ : Fin m) := Fin.le_iff_val_le_val.mpr (Nat.le_succ _)
  have hΔ := (hdiff (A.test i).path (A.test i).geometry sign sign j ⟨j.val + 1, h⟩ ⟨j.val + 1, h⟩ j ⟨j.val + 1, h⟩ z
    _ hzj hzj1 hjle le_rfl (le_refl (j.val + 1)) hjle horder herr hB0 hbg).2 le_rfl
  set f := (A.test i).path.referenceLog j z.re with hf
  have hf1 : 1 ≤ f := ((A.test i).geometry.reference_positive sign j j z.re hzj.1).le
  have hnext : (A.test i).path.referenceLog ⟨j.val + 1, h⟩ z.re ≤ f := horder hjle
  have hΔ' : ‖((A.test i).geometry.determination sign j).scale ⟨j.val + 1, h⟩ z -
      ((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ ≤
        Real.exp (D₀ * f) * (Bd.constant * Real.exp (-Bd.fringePrecision * X)) :=
    hΔ.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnext hD₀.le)) hB0)
  -- the own scale is large
  have hXlow : Real.exp f / (1 + f) ^ A.bufferBound ≤ X := by
    have hbuf := (A.test i).geometry.retained_buffer sign j j z le_rfl hzj
    have h1f : 1 ≤ 1 + f := by linarith
    have hpow : (1 + f) ^ (A.test i).geometry.bufferPower ≤ (1 + f) ^ A.bufferBound :=
      pow_le_pow_right₀ h1f (A.buffer_bound i)
    refine le_trans ?_ hbuf
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpow
  -- the entering cost is at most linear in the reference logarithm
  have hD : (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ ≤ c₁ + c₂ * f := by
    have hCg := A.geometry_bound i
    have hCg0 := (A.test i).geometry.constant_positive
    have hc₂f : 0 ≤ c₂ * f := mul_nonneg (by rw [hc₂]; positivity) (by linarith)
    have hc₁ : Cc ≤ c₁ := le_add_of_nonneg_right (abs_nonneg _)
    by_cases hlarge : (A.test i).geometry.constant < (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩
    · have hpos1 : 0 < (⟨j.val + 1, h⟩ : Fin m).val := Nat.succ_pos _
      have hspeed := (A.test i).geometry.exceptional_large_speed sign ⟨j.val + 1, h⟩ hpos1 z.re hzj1.1 hlarge
      have hidx : (⟨(⟨j.val + 1, h⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hidx] at hspeed
      have hrate := ((A.test i).geometry.real_rate_bounds sign j j z.re hzj.1).2
      have hfloor : (A.test i).path.anchor - A.startFloor < z.re :=
        lt_of_le_of_lt (A.start_floor i sign ⟨j.val + 1, h⟩ hpos1) hzj1.1
      set Dv := (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ with hDv
      set Cg := (A.test i).geometry.constant with hCgdef
      set pp := (A.test i).geometry.polylogPower with hpp
      have hf0 : 0 < f := by linarith
      have hlogf : 0 ≤ Real.log f := Real.log_nonneg hf1
      have hlogf' : 1 + Real.log f ≤ f := by linarith [Real.log_le_sub_one_of_pos hf0]
      -- exp Dv ≤ Cg² f (1 + log f)^pp exp (anchor − u)
      have h1 : Real.exp Dv ≤ Cg * (Cg * f * (1 + Real.log f) ^ pp) *
          Real.exp ((A.test i).path.anchor - z.re) := by
        have hle := hspeed.trans hrate
        have hea : Real.exp Dv * Real.exp (z.re - (A.test i).path.anchor) ≤ Cg * (Cg * f * (1 + Real.log f) ^ pp) := by
          rw [div_le_iff₀ hCg0] at hle
          linarith
        have hsplit : Real.exp Dv = Real.exp Dv * Real.exp (z.re - (A.test i).path.anchor) *
            Real.exp ((A.test i).path.anchor - z.re) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hea (Real.exp_pos _).le
      have h2 : f * (1 + Real.log f) ^ pp ≤ Real.exp (c₂ * f) := by
        have hp1 : (1 + Real.log f) ^ pp ≤ f ^ pp := pow_le_pow_left₀ (by linarith) hlogf' _
        have hp2 : f ^ (pp + 1) ≤ f ^ (A.polylogBound + 1) :=
          pow_le_pow_right₀ hf1 (Nat.succ_le_succ (A.polylog_bound i))
        have hp3 : f ^ (A.polylogBound + 1) ≤ Real.exp f ^ (A.polylogBound + 1) :=
          pow_le_pow_left₀ hf0.le (by linarith [Real.add_one_le_exp f]) _
        have hp4 : Real.exp f ^ (A.polylogBound + 1) = Real.exp (c₂ * f) := by
          rw [hc₂, ← Real.exp_nat_mul]
          norm_num
        calc f * (1 + Real.log f) ^ pp ≤ f * f ^ pp := mul_le_mul_of_nonneg_left hp1 hf0.le
          _ = f ^ (pp + 1) := by ring
          _ ≤ _ := hp2.trans (hp3.trans hp4.le)
      have h3 : Real.exp ((A.test i).path.anchor - z.re) ≤ Real.exp A.startFloor :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp Dv ≤ Real.exp (2 * Real.log Cc + A.startFloor + c₂ * f) := by
        have hCgCc : Cg * Cg ≤ Cc * Cc := mul_le_mul hCg hCg hCg0.le hCc0.le
        have hfpos : 0 ≤ f * (1 + Real.log f) ^ pp := by positivity
        calc Real.exp Dv ≤ Cg * (Cg * f * (1 + Real.log f) ^ pp) * Real.exp ((A.test i).path.anchor - z.re) := h1
          _ = (Cg * Cg) * (f * (1 + Real.log f) ^ pp) * Real.exp ((A.test i).path.anchor - z.re) := by ring
          _ ≤ (Cc * Cc) * Real.exp (c₂ * f) * Real.exp A.startFloor := by
              apply mul_le_mul ?_ h3 (Real.exp_pos _).le (by positivity)
              exact mul_le_mul hCgCc h2 hfpos (by positivity)
          _ = Real.exp (2 * Real.log Cc + A.startFloor + c₂ * f) := by
              rw [Real.exp_add, Real.exp_add, show 2 * Real.log Cc = Real.log Cc + Real.log Cc by ring,
                Real.exp_add, Real.exp_log hCc0]
              ring
      have h5 := Real.exp_le_exp.mp h4
      have h6 : 2 * Real.log Cc + A.startFloor ≤ |2 * Real.log Cc + A.startFloor| := le_abs_self _
      linarith
    · push_neg at hlarge
      linarith
  obtain ⟨hclose, hfar'⟩ := hfar f X rJ hXlow
  calc 2 * Kg * (‖((A.test i).geometry.determination sign j).scale ⟨j.val + 1, h⟩ z -
        ((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ +
          (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩)
      ≤ 2 * Kg * (1 + (c₁ + c₂ * f)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hΔ'.trans hclose) hD) (by linarith)
    _ ≤ η * X := hfar'


/-- **The weighted children of a member from its growth.** On a controlled family with differentiated bounds, where the
member grows at a constant `K ≥ 0` at a request reading the words of the family, the children `c ∈ P` of a prefix of
the band `j` are demanded on the admitted owning fringe and the side weight is at least `4K/ρ`, the weighted children lose
at most `ρ` of their exponents along every word of the family's request, past one threshold in its expressions. -/
theorem weighted_children_of_growth (A : ControlledPacketTests F b R ι) {E : ∀ i, PacketEvaluation C (A.test i)}
    (Bd : DifferentiatedPacketBounds A E) {L : PacketRequest m n k b} {Kg : ℝ} (G : PacketLabelGrowth A E L Kg)
    (hKg : 0 ≤ Kg) (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (α : Space j.val) (P : Finset ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (words : R.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (demand : ∀ i, ∀ c ∈ P, ∀ z ∈ (A.test i).admittedRegion Hd sign j .fringe,
      (A.test i).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : ∀ i, 4 * Kg ≤ ρ * (A.test i).geometry.sideWeight) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i, ∀ c ∈ P, ∀ z ∈ (A.test i).admittedRegion Bd.threshold sign j .fringe, Hw.Ready (A.test i).path z.re →
        ∀ w ∈ R.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i) sign j c qp.1 z *
            ((E i).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hg, hHg, Gat⟩ := G
  have hη : 0 < ρ / 2 := half_pos hρ
  obtain ⟨Hc, hHc, close⟩ := exists_narrowing_threshold A Bd sign j h hKg hη
  have side' : ∀ i, 2 * Kg ≤ ρ / 2 * (A.test i).geometry.sideWeight := fun i => by
    have := side i
    linarith
  have narrowed := narrowed_children_of_growth Gat hKg sign j h α P words demand side' close
  have hHn : ∀ e ∈ (⟨Hg.comparisons ++ (Hd.comparisons ++ Hc.comparisons)⟩ : RateThreshold m).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hHg e h1
    rcases List.mem_append.mp h2 with h3 | h4
    · exact hHd e h3
    · exact hHc e h4
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted_children_of_narrowed Bd sign j α P hη zero_le_one hHn narrowed
  refine ⟨Mc, Hw, hMc, hHw, fun i c hc z hz hr w hw' => ?_⟩
  have hbound := hw i c hc z hz hr w hw'
  rwa [show 2 * (ρ / 2) = ρ by ring] at hbound


section Demand

variable {s : ℕ} {A : PacketTuple C s}

/-- **The members' children are demanded.** At a transition which a transition of the output reads, every child of a
member's source truncation there is a main demand of the demand of the frame and the members on its owning fringe. -/
theorem memberRequest_childDemand (tree : PacketTree m n b) {S : PacketRequest m n k b} {T : PacketTest F n b R}
    {t t' : TransitionRequest m} (ht : t ∈ S.transitions) (ht' : t' ∈ memberTransitions A t) (e : Fin s) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues t'.budget).terms) {z : ℂ}
    (hz : z ∈ T.ownerRegion t'.sign t'.band .fringe) :
    T.MainDemandAt (memberRequest A tree S) t'.sign (PacketLabel.child t'.band t'.prefixValues a) z := by
  refine Or.inr ⟨(⟨t'.sign, PacketLabel.child t'.band t'.prefixValues a, none, t'.band, .fringe⟩ : PacketDomainUse m),
    ?_, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨t', ht',
    List.mem_flatMap.mpr ⟨e, List.mem_finRange e,
      List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ (Finset.mem_toList.mpr ha), rfl⟩⟩⟩⟩)

/-- **The members' zero child is demanded.** At a transition which a transition of the output reads, the zero child is a
main demand of the demand of the frame and the members on its owning fringe, also where it is not a child. -/
theorem memberRequest_zeroChildDemand (tree : PacketTree m n b) {S : PacketRequest m n k b} {T : PacketTest F n b R}
    {t t' : TransitionRequest m} (ht : t ∈ S.transitions) (ht' : t' ∈ memberTransitions A t) (e : Fin s) {z : ℂ}
    (hz : z ∈ T.ownerRegion t'.sign t'.band .fringe) :
    T.MainDemandAt (memberRequest A tree S) t'.sign (PacketLabel.child t'.band t'.prefixValues 0) z := by
  refine Or.inr ⟨(⟨t'.sign, PacketLabel.child t'.band t'.prefixValues 0, none, t'.band, .fringe⟩ : PacketDomainUse m),
    ?_, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨t', ht',
    List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_map.mpr ⟨0, List.mem_cons_self, rfl⟩⟩⟩⟩)

/-- The members' children at a transition which a transition of the output reads are demanded on the admitted owning
fringe, at every threshold, in every request containing the demand of the frame and the members. -/
theorem memberRequest_childDemand_admitted (tree : PacketTree m n b) {S L : PacketRequest m n k b}
    (hL : (memberRequest A tree S).Refines L) (fam : ControlledPacketTests F b R ι) {t t' : TransitionRequest m}
    (ht : t ∈ S.transitions) (ht' : t' ∈ memberTransitions A t) (e : Fin s) (Hd : RateThreshold m) :
    ∀ i, ∀ a ∈ (sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues t'.budget).terms,
      ∀ z ∈ (fam.test i).admittedRegion Hd t'.sign t'.band .fringe,
        (fam.test i).MainDemandAt L t'.sign (PacketLabel.child t'.band t'.prefixValues a) z :=
  fun i _ ha z hz => mainDemandAt_of_refines hL (memberRequest_childDemand tree ht ht' e ha hz.1)

/-- The members' zero child at a transition which a transition of the output reads is demanded on the admitted owning
fringe, at every threshold, in every request containing the demand of the frame and the members. -/
theorem memberRequest_zeroChildDemand_admitted (tree : PacketTree m n b) {S L : PacketRequest m n k b}
    (hL : (memberRequest A tree S).Refines L) (fam : ControlledPacketTests F b R ι) {t t' : TransitionRequest m}
    (ht : t ∈ S.transitions) (ht' : t' ∈ memberTransitions A t) (e : Fin s) (Hd : RateThreshold m) :
    ∀ i, ∀ z ∈ (fam.test i).admittedRegion Hd t'.sign t'.band .fringe,
      (fam.test i).MainDemandAt L t'.sign (PacketLabel.child t'.band t'.prefixValues 0) z :=
  fun i z hz => mainDemandAt_of_refines hL (memberRequest_zeroChildDemand tree ht ht' e hz.1)

end Demand

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_far_reference
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.referenceLog_antitone_of_adjacent
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_narrowing_threshold
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_children_of_growth
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_childDemand
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_childDemand_admitted
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_zeroChildDemand
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_zeroChildDemand_admitted
