import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodRatio
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The cutoff conditions at the far-ready source points of late members

Along a uniform prefix family at the last band whose coupling's far threshold waits for the forward
window, the conditions of the terminal cutoff record (small geometry error, thin rooms, gaps between
the reference logarithms, their order and the domination of the normalizer by the cutoff baseline)
are one threshold over the family's expressions without the anchor clock together with one absolute
time. So on late members they hold at every far-ready point of a source, and from one backstep
before the working anchor on.
Source: 03-separation.tex:91–112,435–500,1065–1147,1335–1374.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem uniform_terminal_linear_le_exp_over_poly {M : ℕ} {c D A0 B0 : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hB0 : 0 ≤ B0) :
    ∀ᶠ t in atTop, A0 + B0 * t ≤ c * Real.exp t / (D * (1 + t) ^ M) := by
  have hone : (0 : ℝ) < 1 := by norm_num
  let Kcoef : ℝ := 1 + |A0| + B0
  have hKcoef : 0 < Kcoef := by
    dsimp [Kcoef]
    linarith [abs_nonneg A0]
  let factor : ℝ := c / (D * (2 : ℝ) ^ M)
  have hfactor : 0 < factor := by
    dsimp [factor]
    exact div_pos hc (mul_pos hD (pow_pos (by norm_num : (0 : ℝ) < 2) _))
  have hpoly :=
    ((isLittleO_pow_exp_pos_mul_atTop (M + 1) hone).const_mul_left Kcoef).bound hfactor
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hpoly
  refine Filter.eventually_atTop.mpr ⟨max T 1, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hb := hT t ((le_max_left _ _).trans ht)
  rw [Real.norm_of_nonneg (mul_nonneg hKcoef.le (pow_nonneg ht0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  have hspan : (1 + t) ^ M ≤ (2 * t) ^ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one ht0) (by linarith) _
  have htwo : (2 * t) ^ M = (2 : ℝ) ^ M * t ^ M := by rw [mul_pow]
  have hA : A0 + B0 * t ≤ Kcoef * t := by
    have hA0 : A0 ≤ |A0| * t := by
      have habs : A0 ≤ |A0| := le_abs_self _
      have hmul : |A0| * 1 ≤ |A0| * t :=
        mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
      exact habs.trans (by simpa using hmul)
    calc
      A0 + B0 * t ≤ |A0| * t + B0 * t := add_le_add_left hA0 _
      _ = (|A0| + B0) * t := by ring
      _ ≤ Kcoef * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht0
        dsimp [Kcoef]
        linarith
  have hleft : (A0 + B0 * t) * (1 + t) ^ M ≤ (c / D) * Real.exp t := by
    calc
      (A0 + B0 * t) * (1 + t) ^ M ≤ (Kcoef * t) * (1 + t) ^ M :=
        mul_le_mul_of_nonneg_right hA (pow_nonneg (add_nonneg zero_le_one ht0) _)
      _ ≤ (Kcoef * t) * (2 * t) ^ M :=
        mul_le_mul_of_nonneg_left hspan (mul_nonneg hKcoef.le ht0)
      _ = (Kcoef * t) * ((2 : ℝ) ^ M * t ^ M) := by rw [htwo]
      _ = (2 : ℝ) ^ M * (Kcoef * t ^ (M + 1)) := by
        rw [pow_succ]
        ring
      _ ≤ (2 : ℝ) ^ M * (factor * Real.exp t) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (c / D) * Real.exp t := by
        have hpow : (2 : ℝ) ^ M ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
        calc
          (2 : ℝ) ^ M * (factor * Real.exp t) =
              (2 : ℝ) ^ M * ((c / (D * (2 : ℝ) ^ M)) * Real.exp t) := by
                rw [show factor = c / (D * (2 : ℝ) ^ M) by rfl]
          _ = ((2 : ℝ) ^ M * (c / (D * (2 : ℝ) ^ M))) * Real.exp t := by
                rw [← mul_assoc]
          _ = ((2 : ℝ) ^ M * c / (D * (2 : ℝ) ^ M)) * Real.exp t := by
                rw [mul_div]
          _ = (c * (2 : ℝ) ^ M / (D * (2 : ℝ) ^ M)) * Real.exp t := by
                rw [mul_comm ((2 : ℝ) ^ M) c]
          _ = (c / D) * Real.exp t := by rw [mul_div_mul_right _ _ hpow]
  have hden : 0 < D * (1 + t) ^ M :=
    mul_pos hD (pow_pos (add_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht1)) _)
  have hscaled : (A0 + B0 * t) * (D * (1 + t) ^ M) ≤ c * Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_left hleft hD.le
    have hrewrite : D * ((A0 + B0 * t) * (1 + t) ^ M) =
        (A0 + B0 * t) * (D * (1 + t) ^ M) := by ring
    have hpay : D * ((c / D) * Real.exp t) = c * Real.exp t := by
      calc
        D * ((c / D) * Real.exp t) = (D * (c / D)) * Real.exp t := by rw [← mul_assoc]
        _ = c * Real.exp t := by rw [mul_div_cancel₀ _ hD.ne']
    rw [hrewrite] at hmul
    rw [hpay] at hmul
    exact hmul
  exact (le_div_iff₀ hden).mpr hscaled

private theorem uniform_terminal_stored_at {a C B Mbg K sf c t Lp D A0 B0 : ℝ} {N : ℕ}
    (hA0 : A0 = Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 + B * Real.log K + Mbg)
    (hB0 : B0 = C + B) (hC : 0 ≤ C) (hK : 1 < K) (hLp : Lp ≤ t) (hsf : 0 < sf)
    (hlin : A0 + B0 * t ≤ c * Real.exp t / (D * (1 + t) ^ N)) :
    (1 + |a|) * Real.exp (C * Lp) * Real.exp (1 + B * (t + Real.log K) + Mbg) ≤
      (sf ^ 2 / 2) * Real.exp (c * Real.exp t / (D * (1 + t) ^ N)) := by
  have hpos1 : (0 : ℝ) < 1 + |a| := by linarith [abs_nonneg a]
  have hsfpos : 0 < sf ^ 2 / 2 := div_pos (sq_pos_of_pos hsf) (by norm_num)
  have hlin' := hlin
  rw [hA0, hB0] at hlin'
  set L1 : ℝ := Real.log (1 + |a|)
  set Lsf : ℝ := Real.log (sf ^ 2 / 2)
  set rest : ℝ := 1 + B * (t + Real.log K) + Mbg
  set big : ℝ := L1 - Lsf + 1 + B * Real.log K + Mbg + (C + B) * t
  have hexp : L1 + C * t + rest = big + Lsf := by
    dsimp [L1, Lsf, rest, big]
    ring
  have hleft : (1 + |a|) * Real.exp (C * Lp) *
      Real.exp (1 + B * (t + Real.log K) + Mbg) ≤
      (1 + |a|) * Real.exp (C * t) *
        Real.exp (1 + B * (t + Real.log K) + Mbg) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLp hC))
      hpos1.le
  have hid : (1 + |a|) * Real.exp (C * t) *
      Real.exp (1 + B * (t + Real.log K) + Mbg) =
      (sf ^ 2 / 2) * Real.exp (Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 +
        B * Real.log K + Mbg + (C + B) * t) := by
    calc
      (1 + |a|) * Real.exp (C * t) * Real.exp rest =
          Real.exp L1 * Real.exp (C * t) * Real.exp rest := by
            rw [← Real.exp_log hpos1]
      _ = Real.exp (L1 + C * t + rest) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (big + Lsf) := by rw [hexp]
      _ = Real.exp big * Real.exp Lsf := by rw [Real.exp_add]
      _ = Real.exp Lsf * Real.exp big := mul_comm _ _
      _ = (sf ^ 2 / 2) * Real.exp big := by rw [Real.exp_log hsfpos]
  calc
    _ ≤ (1 + |a|) * Real.exp (C * t) *
        Real.exp (1 + B * (t + Real.log K) + Mbg) := hleft
    _ = (sf ^ 2 / 2) * Real.exp (Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 +
        B * Real.log K + Mbg + (C + B) * t) := hid
    _ ≤ (sf ^ 2 / 2) * Real.exp (c * Real.exp t / (D * (1 + t) ^ N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin')
        (div_nonneg (sq_nonneg _) (by norm_num))

private theorem uniform_terminal_later_real_le
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool}
    {j child l : Fin m} {z : ℂ} {δ T eMin : ℝ}
    (hδ : 0 < δ) (hT1 : 1 ≤ T) (heMin : 0 < eMin)
    (heps : ∀ j, eMin ≤ (A.test i).geometry.epsilon j)
    (hscalar : ∀ g rate : ℝ, T ≤ g →
      rate ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower →
      Real.exp (-g + 2) * (1 + (2 * A.commonBound / eMin) * rate) ≤ δ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjchild : j ≤ child)
    (hchildl : child < l) (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re)
    (herror : (A.test i).geometry.error.value z.re ≤ 1 / 2)
    (hgap : T ≤ (A.test i).path.referenceLog child z.re -
      (A.test i).path.referenceLog l z.re) :
    (((A.test i).geometry.determination sign j).scale l z).re ≤
      δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let rateGap := P.rate child z.re - P.rate l z.re
  have hg : T ≤ g := hgap
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith)
    (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : rateGap ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hscalar g rateGap hg hrate'
  have hr0 : 0 ≤ rateGap :=
    sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have hej : eMin ≤ geometry.epsilon j := heps j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ 2 * A.commonBound / eMin := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ 2 * A.commonBound / eMin :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) A.commonBound_positive.le) heMin hej
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl
    hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * rateGap) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + (2 * A.commonBound / eMin) * rateGap) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr0))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr0)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

private def uniformTerminalTailProp {R : PacketRequest m n k b}
    (test : PacketTest F n b R) (delta gapLevel : ℝ) : Prop :=
  ∀ (sign : Bool) (j child l : Fin m) (z : ℂ),
    z ∈ (test.geometry.room sign j).domain → j ≤ child → child < l →
    0 ≤ signedHeight sign z →
    signedHeight sign z ≤ (test.geometry.room sign j).good z.re →
    test.geometry.error.value z.re ≤ 1 / 2 →
    gapLevel ≤ test.path.referenceLog child z.re - test.path.referenceLog l z.re →
    ((test.geometry.determination sign j).scale l z).re ≤
      delta * ((test.geometry.determination sign j).scale child z).re

private theorem uniformTerminalTailProp_of_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁) {delta gapLevel : ℝ}
    (h : uniformTerminalTailProp test₁ delta gapLevel) :
    uniformTerminalTailProp test₀ delta gapLevel := by
  cases hrequest
  have hEq : test₀ = test₁ := eq_of_heq htest
  rw [hEq]
  exact h

private def uniformTerminalCosineLogProp {R : PacketRequest m n k b}
    (test : PacketTest F n b R) (p : Fin m) (K : ℝ) : Prop :=
  ∀ (r child l : Fin m) (u : ℝ),
    test.geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
    (∀ t, t < child → F.coefficient r t = 0) →
    Antitone (fun t => test.path.referenceLog t u) →
    Real.log (1 + test.path.referenceLog l u) ≤
      test.path.referenceLog child u + Real.log K

private theorem uniformTerminalCosineLogProp_of_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁) {p : Fin m} {K : ℝ}
    (h : uniformTerminalCosineLogProp test₁ p K) :
    uniformTerminalCosineLogProp test₀ p K := by
  cases hrequest
  have hEq : test₀ = test₁ := eq_of_heq htest
  rw [hEq]
  exact h

private def uniformTerminalAfterProp {R : PacketRequest m n k b}
    (test : PacketTest F n b R) (p : Fin m) (u : ℝ) (a delta gapLevel K coeffMin sourceFloor
      commonBound : ℝ) (bufferPower : ℕ) : Prop :=
  test.geometry.error.value u ≤ min delta (1 / 2) ∧
    (∀ sign j z, z.re = u → z ∈ (test.geometry.room sign j).domain → |z.im| ≤ 1) ∧
    (∀ i l, i < l → gapLevel ≤ test.path.referenceLog i u - test.path.referenceLog l u) ∧
    Antitone (fun t => test.path.referenceLog t u) ∧
    ∀ child : Fin m,
      (1 + |a|) * Real.exp (test.geometry.constant * test.path.referenceLog p u) *
        Real.exp (1 + (bufferPower : ℝ) * (test.path.referenceLog child u + Real.log K) +
          (R.taylorOrder + 2 : ℝ) * commonBound) ≤
      (sourceFloor ^ 2 / 2) * Real.exp (coeffMin * Real.exp (test.path.referenceLog child u) /
        (2 * (commonBound + 1) *
          (1 + test.path.referenceLog child u) ^ (bufferPower + 5)))

private theorem uniformTerminalAfterProp_of_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁) {p : Fin m}
    {u a delta gapLevel K coeffMin sourceFloor commonBound : ℝ} {bufferPower : ℕ}
    (h : uniformTerminalAfterProp test₁ p u a delta gapLevel K coeffMin sourceFloor
      commonBound bufferPower) :
    uniformTerminalAfterProp test₀ p u a delta gapLevel K coeffMin sourceFloor
      commonBound bufferPower := by
  cases hrequest
  have hEq : test₀ = test₁ := eq_of_heq htest
  rw [hEq]
  exact h

private def uniformTerminalSourceErrorProp {R : PacketRequest m n k b}
    (test : PacketTest F n b R) (u a sourcePrecision : ℝ) : Prop :=
  test.geometry.error.value u ≤ sourcePrecision ^ 2 / (2 * (1 + |a|))

private theorem uniformTerminalSourceErrorProp_of_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁) {u a sourcePrecision : ℝ}
    (h : uniformTerminalSourceErrorProp test₁ u a sourcePrecision) :
    uniformTerminalSourceErrorProp test₀ u a sourcePrecision := by
  cases hrequest
  have hEq : test₀ = test₁ := eq_of_heq htest
  rw [hEq]
  exact h

private theorem samePacketPath_from_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁) :
    SamePacketPath test₀ test₁ := by
  cases hrequest
  obtain rfl := eq_of_heq htest
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem uniform_rateExpr_eval_same_referenceLog {k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (href : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) (u : ℝ) : e.eval P u = e.eval Q u := by
  induction e with
  | constant c => rfl
  | logarithm j => exact congrFun (congrFun href j) u
  | scale j =>
      change Real.exp (P.referenceLog j u) = Real.exp (Q.referenceLog j u)
      rw [href]
  | speed j =>
      change deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
      rw [href]
  | add a b iha ihb => simp [RateExpression.eval, iha, ihb]
  | mul a b iha ihb => simp [RateExpression.eval, iha, ihb]
  | inv a ih => simp [RateExpression.eval, ih]
  | exp a ih => simp [RateExpression.eval, ih]
  | log a ih => simp [RateExpression.eval, ih]
  | sinceAnchor => simp [RateExpression.eval, hanchor]

private theorem uniformReady_of_samePacketPath
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hpath : SamePacketPath test₀ test₁) (Hnew Hold : RateThreshold m)
    (hdom : ∀ e ∈ Hold.comparisons,
      ∃ t ∈ Hnew.comparisons, e.1 = t.1 ∧ e.2 ≤ t.2)
    (u : ℝ) (hready : Hnew.Ready test₀.path u) : Hold.Ready test₁.path u := by
  obtain ⟨_, href, _, _, hanchor, _⟩ := hpath
  intro e he
  obtain ⟨t, ht, heq, hle⟩ := hdom e he
  have hvalue := hready t ht
  have heval := uniform_rateExpr_eval_same_referenceLog href hanchor t.1 u
  rw [heq, ← heval]
  exact le_trans hle hvalue

private theorem room_mem_of_test_heq
    {R₀ R₁ : PacketRequest m n k b}
    {test₀ : PacketTest F n b R₀} {test₁ : PacketTest F n b R₁}
    (hrequest : R₀ = R₁) (htest : HEq test₀ test₁)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (test₀.geometry.room sign j).domain) :
    z ∈ (test₁.geometry.room sign j).domain := by
  cases hrequest
  have hEq : test₀ = test₁ := eq_of_heq htest
  rw [← hEq]
  exact hz

private theorem uniformTerminalIndexLeLast {p : Fin m} (last : p.val + 1 = m)
    (j : Fin m) : j ≤ p := by
  rw [Fin.le_iff_val_le_val]
  have hj := j.isLt
  omega

/-- On late members of a uniform terminal family, a cutoff record whose conditions hold at every far-ready
source point. Source: 03-separation.tex:91–112,435–500,1065–1147,1335–1374. -/
theorem exists_uniform_terminal_cutoff (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    (floor : P.source.StartFloor)
    (hfar : LateFarDominance P.source.family P.coupling.control.far.threshold) :
    ∃ N : ℕ, ∀ q, N ≤ q →
      ∃ cutoff : ZeroTargets.TerminalCutoffReady (P.member q).coupled (P.member q).control a
          (P.member q).coupled.sourcePrecision,
        cutoff.start ≤ (P.source.family.test q).workingAnchor ∧
        ZeroTargets.TerminalCutoffAt (P.member q) a cutoff := by
  classical
  let A := P.source.family
  let G := P.coupling.coupled
  let Q := P.coupling.control
  let last := packetLastBand C
  have hlast : last.val + 1 = m := packetLastBand_last C

  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let positiveCoeff : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun t => 0 < F.coefficient t.1 t.2
  let coeffValues := positiveCoeff.image fun t => F.coefficient t.1 t.2
  let coeffMin : ℝ := if h : coeffValues.Nonempty then coeffValues.min' h else 1
  have hcoeffMinPos : 0 < coeffMin := by
    by_cases h : coeffValues.Nonempty
    · rw [show coeffMin = coeffValues.min' h by simp [coeffMin, h]]
      have hmem := Finset.min'_mem coeffValues h
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact (Finset.mem_filter.mp ht).2
    · rw [show coeffMin = 1 by simp [coeffMin, h]]
      exact zero_lt_one
  have hcoeffMinLe : ∀ r child, 0 < F.coefficient r child → coeffMin ≤ F.coefficient r child := by
    intro r child hpos
    have hmem : F.coefficient r child ∈ coeffValues :=
      Finset.mem_image.mpr ⟨(r, child), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
    have hne : coeffValues.Nonempty := ⟨F.coefficient r child, hmem⟩
    rw [show coeffMin = coeffValues.min' hne by simp [coeffMin, hne]]
    exact Finset.min'_le _ _ hmem

  obtain ⟨eMin, heMin, heps⟩ := exists_common_epsilon_lower Q
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  have hKgap : 0 ≤ 2 * A.commonBound / eMin :=
    div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) heMin.le
  obtain ⟨T, hT1, hscalar⟩ := exists_exp_gap_polynomial_small A.commonBound
    (2 * A.commonBound / eMin) Q.polylogPower A.commonBound_positive hKgap hδ

  let Mbg : ℝ := (P.request.taylorOrder + 2 : ℝ) * A.commonBound
  let Bpow : ℝ := (Q.bufferPower : ℝ)
  let A0 : ℝ := Real.log (1 + |a|) - Real.log (G.sourcePrecision ^ 2 / 2) +
    1 + Bpow * Real.log K + Mbg
  let B0 : ℝ := A.commonBound + Bpow
  have hB0 : 0 ≤ B0 := add_nonneg A.commonBound_positive.le (Nat.cast_nonneg _)
  have hD : 0 < 2 * (A.commonBound + 1) := by
    exact mul_pos (by norm_num) (by linarith [A.commonBound_positive])
  have hlin := uniform_terminal_linear_le_exp_over_poly
    (M := Q.bufferPower + 5) (c := coeffMin) (D := 2 * (A.commonBound + 1))
    (A0 := A0) (B0 := B0) hcoeffMinPos hD hB0
  obtain ⟨Tlin, hTlin⟩ := Filter.eventually_atTop.mp hlin

  have herrorTolPos : 0 < min (min δ (1 / 2))
      (G.sourcePrecision ^ 2 / (2 * (1 + |a|))) := by
    apply lt_min
    · exact lt_min hδ (by norm_num)
    · apply div_pos (sq_pos_of_pos G.sourcePrecision_positive)
      positivity
  let errorTol := min (min δ (1 / 2))
    (G.sourcePrecision ^ 2 / (2 * (1 + |a|)))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds herrorTolPos))

  let level : ℝ := max A.commonBound (max (max Tlin 1) T)
  have hcommonLevel : A.commonBound ≤ level := le_max_left _ _
  have hTlinLevel : Tlin ≤ level :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have honeLevel : 1 ≤ level := by
    dsimp [level]
    exact (le_max_right Tlin 1).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hTLevel : T ≤ level := by
    dsimp [level]
    exact (le_max_right (max Tlin 1) T).trans (le_max_right _ _)
  let H : RateThreshold m :=
    ⟨(A.threshold.comparisons.filter fun e => e.1.ClockFree).map
      (fun e => (e.1, max e.2 level))⟩
  have hHClockFree : H.ClockFree := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, heq⟩
    rcases List.mem_filter.mp he₀ with ⟨_, hfree⟩
    have hfst : e.1 = e₀.1 := (congrArg Prod.fst heq).symm
    rw [hfst]
    exact of_decide_eq_true hfree
  have hHGate : familyGate A H := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, heq⟩
    rcases List.mem_filter.mp he₀ with ⟨heA, _⟩
    exact ⟨e₀, heA, (congrArg Prod.fst heq).symm⟩
  have hLevel (q : ℕ) (u : ℝ) (e : RateExpression m × ℝ)
      (he : e ∈ A.threshold.comparisons) (hfree : e.1.ClockFree)
      (hready : H.Ready (A.test q).path u) :
      level ≤ e.1.eval (A.test q).path u := by
    have hfiltered : e ∈ A.threshold.comparisons.filter fun x => x.1.ClockFree := by
      simp only [List.mem_filter]
      exact ⟨he, by simpa using hfree⟩
    have hmem : (e.1, max e.2 level) ∈ H.comparisons := by
      simp only [H, List.mem_map]
      exact ⟨e, hfiltered, rfl⟩
    exact (le_max_right _ _).trans (hready _ hmem)

  obtain ⟨Nforward, hforward⟩ := P.source.forward H hHClockFree hHGate
    (P.request.backstep + 1) le_rfl
  obtain ⟨Nfar, hfarH⟩ := hfar H hHClockFree hHGate
  let Herr : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp U)]⟩
  have hErrClockFree : Herr.ClockFree := by
    intro e he
    simp only [Herr, List.mem_singleton] at he
    rcases he with rfl
    simp [RateExpression.ClockFree]
  have hErrGate : familyGate A Herr := by
    intro e he
    simp only [Herr, List.mem_singleton] at he
    rcases he with rfl
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons last
    exact ⟨e, he, heq.symm⟩
  obtain ⟨Nerr, hfarErr⟩ := hfar Herr hErrClockFree hErrGate

  have hstartEventually : ∀ᶠ q : ℕ in atTop,
      U + P.request.backstep + 1 ≤ (A.test q).workingAnchor :=
    P.source.anchors_far.eventually
      (eventually_ge_atTop (U + P.request.backstep + 1))
  obtain ⟨Nstart, hstartEventually⟩ := Filter.eventually_atTop.mp hstartEventually

  have hsmallestLast (q : ℕ) : (A.test q).path.smallestNode = last := by
    apply Fin.ext
    have hsmall := (A.test q).path.smallest_last
    omega

  have hafterFamily (q : ℕ) (u : ℝ) (hf : (A.test q).workingAnchor - P.request.backstep ≤ u)
      (hready : H.Ready (A.test q).path u)
      (herr : A.geometry_error.value u ≤ min δ (1 / 2)) :
      uniformTerminalAfterProp (A.test q) last u a δ T K coeffMin G.sourcePrecision
        A.commonBound Q.bufferPower := by
    have herrq : (A.test q).geometry.error.value u ≤ min δ (1 / 2) :=
      (A.geometry_error_bound q u hf).trans herr
    have hgap (i l : Fin m) (hil : i < l) :
        T ≤ (A.test q).path.referenceLog i u - (A.test q).path.referenceLog l u := by
      obtain ⟨e, he, heq⟩ := A.gap_comparisons i l hil
      have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
      rw [heq] at h
      change level ≤ (A.test q).path.referenceLog i u +
        (-1) * (A.test q).path.referenceLog l u at h
      nlinarith [hTLevel]
    have hlog (j : Fin m) : max Tlin 1 ≤ (A.test q).path.referenceLog j u := by
      obtain ⟨e, he, heq⟩ := A.logarithm_comparisons j
      have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
      rw [heq] at h
      change level ≤ (A.test q).path.referenceLog j u at h
      have hmax : max Tlin 1 ≤ level := by
        dsimp [level]
        exact (le_max_left (max Tlin 1) T).trans (le_max_right _ _)
      exact hmax.trans h
    have hanti : Antitone (fun t => (A.test q).path.referenceLog t u) := by
      intro i l hil
      rcases lt_or_eq_of_le hil with hlt | heq
      · exact sub_nonneg.mp (zero_le_one.trans (hT1.trans (hgap i l hlt)))
      · simp [heq]
    refine ⟨herrq, ?_, ?_, hanti, ?_⟩
    · intro sign j z hzu hz
      have hstart : ((A.test q).geometry.room sign j).start < u := by
        simpa only [(A.test q).geometry.common_start sign j, hzu] using hz.1
      have hspeed : A.commonBound ≤ (A.test q).path.rate j u := by
        obtain ⟨e, he, heq⟩ := A.speed_comparisons j
        have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
        rw [heq] at h
        change level ≤ (A.test q).path.rate j u at h
        exact hcommonLevel.trans h
      have hconstant : (A.test q).geometry.constant ≤ (A.test q).path.rate j u :=
        (A.geometry_bound q).trans hspeed
      have hpos := (A.test q).geometry.rates_positive sign j u hstart
      have hwidth := (A.test q).geometry.angular_width sign j z hz
      rw [hzu] at hwidth
      exact hwidth.trans ((div_le_one hpos).mpr hconstant)
    · intro i l hil
      exact hgap i l hil
    · intro child
      let t := (A.test q).path.referenceLog child u
      have htlin : Tlin ≤ t := (le_max_left _ _).trans (hlog child)
      have ht1 : 1 ≤ t := (le_max_right _ _).trans (hlog child)
      have hLp : (A.test q).path.referenceLog last u ≤ t :=
        hanti (uniformTerminalIndexLeLast hlast child)
      have hcoeffbound :
          (A.test q).geometry.constant + Bpow ≤ B0 := by
        dsimp [B0, Bpow]
        exact add_le_add (A.geometry_bound q) le_rfl
      have hlinear : A0 + ((A.test q).geometry.constant + Bpow) * t ≤
          coeffMin * Real.exp t /
            (2 * (A.commonBound + 1) * (1 + t) ^ (Q.bufferPower + 5)) := by
        have ht0 : 0 ≤ t := by linarith
        calc
          _ ≤ A0 + B0 * t := by nlinarith [hcoeffbound, ht0]
          _ ≤ coeffMin * Real.exp t /
              (2 * (A.commonBound + 1) * (1 + t) ^ (Q.bufferPower + 5)) :=
            hTlin t htlin
      have hstored := uniform_terminal_stored_at (a := a)
        (C := (A.test q).geometry.constant) (B := Bpow) (Mbg := Mbg) (K := K)
        (sf := G.sourcePrecision) (c := coeffMin) (t := t)
        (Lp := (A.test q).path.referenceLog last u)
        (D := 2 * (A.commonBound + 1)) (A0 := A0)
        (B0 := (A.test q).geometry.constant + Bpow)
        (N := Q.bufferPower + 5) rfl rfl
        (A.test q).geometry.constant_positive.le hK hLp G.sourcePrecision_positive hlinear
      simpa [t, A0, Bpow, Mbg] using hstored

  let N : ℕ := max (max Nforward Nstart) (max Nfar Nerr)
  refine ⟨N, ?_⟩
  intro q hq
  have hqForward : Nforward ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hqStart : Nstart ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hqFar : Nfar ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqErr : Nerr ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  let start : ℝ := (A.test q).workingAnchor - P.request.backstep
  have hstartAbove : U ≤ start := by
    dsimp [start]
    have hanchor := hstartEventually q hqStart
    linarith
  have hErrorAt (u : ℝ) (hu : U ≤ u) :
      A.geometry_error.value u ≤ min δ (1 / 2) ∧
      A.geometry_error.value u ≤ G.sourcePrecision ^ 2 / (2 * (1 + |a|)) := by
    have hlt := hU u hu
    constructor
    · exact (le_trans hlt.le (min_le_left _ _))
    · exact (le_trans hlt.le (min_le_right _ _))

  have hmemberAfter (u : ℝ) (hafter :
      uniformTerminalAfterProp (A.test q) last u a δ T K coeffMin G.sourcePrecision
        A.commonBound Q.bufferPower) :
      uniformTerminalAfterProp (P.member q).test (packetLastBand C) u a δ T K coeffMin
        (P.member q).coupled.sourcePrecision (P.member q).family.commonBound
        (P.member q).control.bufferPower := by
    have htransport := uniformTerminalAfterProp_of_heq
      (P.coupling.selection.request q) (P.coupling.selection.tests q) hafter
    simpa only [last, UniformPrefixFamily.member, P.coupling.source_precision_eq q,
      P.coupling.control_buffer q, P.coupling.family_common_bound q] using htransport

  refine ⟨{
    start := start
    delta := δ
    delta_pos := hδ
    gapLevel := T
    gapLevel_one := hT1
    cosineK := K
    cosineK_one := hK
    coeffMin := coeffMin
    coeffMin_pos := hcoeffMinPos
    coeffMin_le := hcoeffMinLe
    coeff_tail := hcoeff
    tail := ?_
    cosine_log := ?_
    after := ?_ }, ?_, ?_⟩
  · change uniformTerminalTailProp (P.member q).test δ T
    exact uniformTerminalTailProp_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) (by
        intro sign j child l z hz hjchild hchildl hheight hgood herr hgap
        exact uniform_terminal_later_real_le G Q (i := q) hδ hT1 heMin
          (fun j => heps q j) hscalar hz hjchild hchildl hheight hgood herr hgap)
  · change uniformTerminalCosineLogProp (P.member q).test last K
    exact uniformTerminalCosineLogProp_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) (by
        intro r child l u hu hr hrl hbefore hanti
        exact hsec q r child l u hu hr hrl hbefore hanti)
  · intro u hu
    have huStart : U ≤ u := hstartAbove.trans hu
    have herror := hErrorAt u huStart
    have hready := hforward q hqForward u (by dsimp [start] at hu; linarith)
    have hafter := hmemberAfter u (hafterFamily q u hu hready herror.1)
    simpa [uniformTerminalAfterProp, UniformPrefixFamily.member,
      SelectedCoupledPrefix.test, SelectedCoupledPrefix.family] using hafter
  · change start ≤ (A.test q).workingAnchor
    dsimp [start]
    exact sub_le_self _ P.request.backstep_nonnegative
  · intro sign sourceIndex z hz hready hnonzero
    have hrequest := P.coupling.selection.request q
    have htest := P.coupling.selection.tests q
    let sourceBand := ((P.member q).coupled.packet () sign).sourceBand sourceIndex
    have hzFamily : z ∈ ((A.test q).geometry.room sign sourceBand).domain :=
      room_mem_of_test_heq hrequest htest hz
    have hcommon : (A.test q).geometry.commonStart < z.re := by
      simpa only [(A.test q).geometry.common_start sign sourceBand] using hzFamily.1
    have hpath : (A.test q).path.start < z.re :=
      path_start_lt_of_band_mem (A.test q).geometry hzFamily
    have hsamePath : SamePacketPath (P.member q).test (A.test q) :=
      samePacketPath_from_heq hrequest htest
    have hfarDom : ∀ e ∈ Q.far.threshold.comparisons,
        ∃ t ∈ (P.member q).control.far.threshold.comparisons,
          e.1 = t.1 ∧ e.2 ≤ t.2 := by
      intro e he
      rw [P.coupling.far q]
      exact ⟨e, he, rfl, le_rfl⟩
    have hreadyFar : Q.far.threshold.Ready (A.test q).path z.re :=
      uniformReady_of_samePacketPath hsamePath (P.member q).control.far.threshold
        Q.far.threshold hfarDom z.re hready
    have hreadyH := hfarH q hqFar z.re hcommon hreadyFar
    have hreadyErr := hfarErr q hqErr z.re hcommon hreadyFar
    have hlogLevel : Real.exp U ≤ (A.test q).path.referenceLog last z.re := by
      have h := hreadyErr (RateExpression.logarithm last, Real.exp U) (by simp [Herr])
      simpa only [RateExpression.eval] using h
    rw [← hsmallestLast q, (A.test q).path.smallest_log z.re hpath] at hlogLevel
    have htime : U ≤ z.re := Real.exp_le_exp.mp hlogLevel
    have herr := hErrorAt z.re htime
    have hstrict : (P.member q).test.geometry.error.value z.re ≤
        (P.member q).coupled.sourcePrecision ^ 2 / (2 * (1 + |a|)) := by
      have hfamily : (A.test q).geometry.error.value z.re ≤
          G.sourcePrecision ^ 2 / (2 * (1 + |a|)) :=
        (A.geometry_error_le_of_mem_room hzFamily).trans herr.2
      change uniformTerminalSourceErrorProp (P.member q).test z.re a
        (P.member q).coupled.sourcePrecision
      have htransport := uniformTerminalSourceErrorProp_of_heq hrequest htest hfamily
      simpa only [P.coupling.source_precision_eq q] using htransport
    have herrBase : A.geometry_error.value z.re ≤ min δ (1 / 2) := herr.1
    have hafter := hafterFamily q z.re ((A.test q).cut_le_re_of_mem_room hzFamily) hreadyH herrBase
    have hmember := hmemberAfter z.re hafter
    exact ⟨hstrict, hmember⟩

end Hilbert16.Separation
