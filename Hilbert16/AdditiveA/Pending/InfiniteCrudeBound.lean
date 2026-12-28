import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.InfiniteData
import Hilbert16.AdditiveA.Pending.InfiniteFields
import Hilbert16.AdditiveA.Pending.InfiniteSoft
import Hilbert16.AdditivePrimitives.ImproperParametric
import Hilbert16.AdditivePrimitives.ParametricContinuity
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialCompact
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Polynomial bounds of the infinite jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators Interval

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

set_option maxHeartbeats 0

private theorem continuousOn_halfLine_slice {m : ℕ} {q a b : ℝ}
    {U : Set (ComplexSpace m)} {f : ℝ → ComplexSpace m → ℂ}
    (hf : ContinuousOn (fun x : ℝ × ComplexSpace m => f x.1 x.2) (Ici q ×ˢ U))
    (hqa : q ≤ a) {z : ComplexSpace m} (hz : z ∈ U) :
    ContinuousOn (fun t => f t z) (Icc a b) := by
  refine hf.comp (continuousOn_id.prodMk continuousOn_const) ?_
  intro t ht
  exact ⟨hqa.trans ht.1, hz⟩

private theorem infiniteValue_continuous_of_data
    (T : InfiniteRadialCoefficientJets C) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {q : ℝ} (hq : C.threshold < q)
    (hdata : ImproperData C.zeroProfileBox
      (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q) :
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      infiniteValue T e.val k word q wz.1 wz.2) (Ici q ×ˢ C.zeroProfileBox) :=
  (infinite_fields_of_data T e hek hk hword hq hdata).1

private theorem infiniteValue_derivative_of_data
    (T : InfiniteRadialCoefficientJets C) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {q : ℝ} (hq : C.threshold < q)
    (hdata : ImproperData C.zeroProfileBox
      (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q) :
    ∀ w z, q < w → z ∈ C.zeroProfileBox →
      HasDerivAt (fun t => infiniteValue T e.val k word q t z)
        (infiniteWordDerivative A T.value (infiniteValue T) e k word q w z) w :=
  (infinite_fields_of_data T e hek hk hword hq hdata).2.2.1

private theorem formalJetDerivative_continuous_on
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) (J : ℕ) (word : List (Fin (S.count + 1 + p))) {q R : ℝ}
    (hq : C.threshold < q) (_hqR : q ≤ R) (z : ComplexSpace (S.count + 1 + p))
    (hz : z ∈ C.zeroProfileBox) :
    ContinuousOn (fun t => formalJetDerivative B e k J word q t z) (Icc q R) := by
  let R' : ℝ := max R (4 * q + 1)
  have hRR' : R ≤ R' := le_max_left _ _
  have hR' : 4 * q < R' := by
    change 4 * q < max R (4 * q + 1)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hword : ParamAnalytic (C.box R')
      (fun s y => formalWord B (e.val + 1) k J q s y) q R' :=
    paramAnalytic_formalWord C (i := e.val + 1) (k := k) (by omega) hk J hq0 (R := R')
  have hrad := paramAnalytic_radialIntegrand C hq hR' e hword
  have hres := paramAnalytic_formalResidual C e hek hk J hq hR'
  have heq : ∀ s y,
      formalWordDeriv B e k J q s y =
        radialIntegrand C q R' e (fun t x => formalWord B (e.val + 1) k J q t x) s y -
          formalResidual C e k J q R' s y := by
    intro s y
    rw [← formalResidual_eq C e hek J q R' s y]
    ring
  have hpa : ParamAnalytic (C.box R') (fun s y => formalWordDeriv B e k J q s y) q R' := by
    refine ⟨?_, ?_⟩
    · intro s hs
      have heq' : formalWordDeriv B e k J q s = fun y =>
          radialIntegrand C q R' e (fun t x => formalWord B (e.val + 1) k J q t x) s y -
            formalResidual C e k J q R' s y := funext (heq s)
      rw [heq']
      exact (hrad.analytic s hs).sub (hres.analytic s hs)
    · have heq' : (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
          formalWordDeriv B e k J q x.1 x.2) = fun x =>
          radialIntegrand C q R' e (fun t y => formalWord B (e.val + 1) k J q t y) x.1 x.2 -
            formalResidual C e k J q R' x.1 x.2 := funext fun x => heq x.1 x.2
      rw [heq']
      exact hrad.continuous.sub hres.continuous
  have hjet := hpa.continuousOn_jet (isOpen_coefBox C R') word
  have hmap : ContinuousOn (fun t : ℝ => (t, zeroPositiveArguments S z)) (Icc q R) :=
    continuousOn_id.prodMk continuousOn_const
  have hcont := hjet.comp hmap (by
    intro t ht
    exact ⟨⟨ht.1, ht.2.trans hRR'⟩, zeroPos_mem_box C hz R'⟩)
  exact hcont

/- Proof sketch. Induction on `k - i` (empty words: constants). Put `J₀ = infiniteOrder A D`,
`M = J₀ / T.cutoff`. For `w ≥ max q M`: `infinite_envelope` (`InfiniteData.lean`) bounds
`V - F_{J₀}` by `K w^(β - J₀) ℓ^length ≤ K w^length` (`β ≤ J₀`, `logWeight_le`, `q > 1`), and
`norm_jet_formalWord_crude` (`RadialCompact.lean:256`, with `R = Q = w`) plus
`(finite_jet_facts Y).2.1`-style identification (or directly `radialWordPartial_eq`) bounds
`F_{J₀}(w)` by a constant times `w^(betaBar + length)`. For `q ≤ w < M` (then `q < M`): the equation
(`infinite_fields_of_data` with `infinite_integrand_data`) and continuity give
`V_e(w) = V_e(M) - ∫ t in w..M, rp/t · Σ T·V_{e+1}`; bound the integrand by `T.bounded` and the
induction hypothesis on the compact range `t ≤ M`, so `‖V_e(w)‖ ≤ const`. Take `P` the larger
exponent and `K` the larger constant (note `w ≥ q > 1`, so `w^P ≥ 1`). -/
/-- The infinite jets grow at most polynomially along the radial path,
uniformly in the inner anchor. Source: `06-additive.tex:978–1002`. -/
theorem infinite_crude_bound (T : InfiniteRadialCoefficientJets C) :
    ∃ K P : ℝ, 0 ≤ K ∧ ∀ i k word q w z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → q ≤ w → z ∈ C.zeroProfileBox →
      ‖infiniteValue T i k word q w z‖ ≤ K * w ^ P := by
  let P : ℝ := betaBar (A := A) (D := D) + (length : ℝ) + 1
  have hP : 0 ≤ P := by
    dsimp [P]
    positivity [betaBar_nonneg (A := A) (D := D)]
  have hpair : ∀ d i k, i ≤ k → k ≤ length → k - i = d →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ word q w z, word.length ≤ D → C.threshold < q → q ≤ w →
        z ∈ C.zeroProfileBox → ‖infiniteValue T i k word q w z‖ ≤ K * w ^ P := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i k hik hk hdiff
      by_cases hd : d = 0
      · have hik' : i = k := by omega
        subst k
        subst d
        refine ⟨1, by norm_num, ?_⟩
        intro word q w z _ hq hqw _
        have hw1 : 1 ≤ w := by linarith [C.threshold_large, hq]
        rw [(infiniteValue_soft T).2.1]
        split_ifs
        · simpa using (Real.one_le_rpow hw1 hP)
        · simp only [norm_zero, one_mul]
          exact Real.rpow_nonneg (by linarith [C.threshold_large, hq]) P
      · have hik' : i < k := by omega
        have hikNext : i + 1 ≤ k := by omega
        have hdiffNext : k - (i + 1) = d - 1 := by omega
        obtain ⟨Kprev, hKprev, hprev⟩ :=
          ih (d - 1) (by omega) (i + 1) k hikNext hk hdiffNext
        let e : Fin length := ⟨i, by omega⟩
        have hek : e.val < k := by exact hik'
        let J₀ : ℕ := infiniteOrder A D
        let R₀ : ℝ := max (C.threshold + 1) ((J₀ : ℝ) / T.cutoff)
        let β : ℝ := betaBar (A := A) (D := D)
        let F : ℝ := (J₀ : ℝ) * formalConst C * errorBase C ^ J₀ * (J₀.factorial : ℝ)
        obtain ⟨Kenv, hKenv, hEnv⟩ := infinite_envelope T hik hk (by rfl)
        have hR₀1 : 1 ≤ R₀ := by
          have h : C.threshold + 1 ≤ R₀ := le_max_left _ _
          linarith [C.threshold_large]
        have hR₀pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) hR₀1
        have hR₀threshold : C.threshold < R₀ := by
          have h : C.threshold + 1 ≤ R₀ := le_max_left _ _
          linarith
        have hR₀cutoff : (J₀ : ℝ) ≤ T.cutoff * R₀ := by
          have h : (J₀ : ℝ) / T.cutoff ≤ R₀ := le_max_right _ _
          rw [div_le_iff₀ T.cutoff_positive] at h
          simpa [mul_comm] using h
        have hβ0 : 0 ≤ β := by
          dsimp [β]
          exact betaBar_nonneg (A := A) (D := D)
        have hF0 : 0 ≤ F := by
          dsimp [F]
          positivity [formalConst_nonneg C, one_le_errorBase C]
        have hKlarge : 0 ≤ Kenv + F := add_nonneg hKenv hF0
        have hPβ : β + (length : ℝ) ≤ P := by
          dsimp [P, β]
          linarith
        have hlarge : ∀ word q w z, word.length ≤ D → C.threshold < q → q ≤ w →
            z ∈ C.zeroProfileBox → R₀ ≤ w →
            ‖infiniteValue T i k word q w z‖ ≤ (Kenv + F) * w ^ P := by
          intro word q w z hword hq hqw hz hR₀w
          have hq1 : 1 ≤ q := by linarith [C.threshold_large]
          have hq0 : 0 < q := by linarith
          have hw1 : 1 ≤ w := hq1.trans hqw
          have hw0 : 0 < w := by linarith
          have hJw : (J₀ : ℝ) ≤ T.cutoff * w := by
            calc
              (J₀ : ℝ) ≤ T.cutoff * R₀ := hR₀cutoff
              _ ≤ T.cutoff * w := mul_le_mul_of_nonneg_left hR₀w T.cutoff_positive.le
          have hEnv' := hEnv word q w z hword hq hqw hJw hz
          have hβword := beta_le_betaBar (A := A) i k hword
          have hlow : w ^ ((slowWordDegree A.degree i k : ℝ) +
                (radialJetWeight S word : ℝ) - (J₀ : ℝ)) ≤
              w ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hw1 (by linarith [show 0 ≤ (J₀ : ℝ) from Nat.cast_nonneg J₀])
          have hlog1 := one_le_logWeight hq0 hqw
          have hlogpow : logWeight q w ^ length ≤ w ^ length :=
            pow_le_pow_left₀ (by linarith) (logWeight_le hq1 hqw) _
          have hprod : w ^ β * w ^ length = w ^ (β + (length : ℝ)) := by
            rw [← Real.rpow_natCast w length, ← Real.rpow_add hw0]
          have hEnvPow :
              w ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - (J₀ : ℝ)) *
                  logWeight q w ^ length ≤ w ^ P := by
            calc
              _ ≤ w ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ)) *
                    w ^ length :=
                mul_le_mul hlow hlogpow (by positivity) (Real.rpow_nonneg hw0.le _)
              _ ≤ w ^ β * w ^ length := by
                gcongr
              _ = w ^ (β + (length : ℝ)) := hprod
              _ ≤ w ^ P := Real.rpow_le_rpow_of_exponent_le hw1 hPβ
          have hEnvBound :
              ‖infiniteValue T i k word q w z -
                formalRadialWordJet B i k J₀ word q w z‖ ≤ Kenv * w ^ P := by
            calc
              _ ≤ Kenv *
                  (w ^ ((slowWordDegree A.degree i k : ℝ) +
                    (radialJetWeight S word : ℝ) - (J₀ : ℝ)) * logWeight q w ^ length) := hEnv'
              _ ≤ Kenv * w ^ P := mul_le_mul_of_nonneg_left hEnvPow hKenv
          have hFraw := norm_jet_formalWord_crude C hik hk J₀ hq hqw le_rfl le_rfl word hword
            (zeroPos_mem_box C hz w)
          have hFbound : ‖formalRadialWordJet B i k J₀ word q w z‖ ≤ F * w ^ P := by
            have hU := isOpen_coefBox C w
            have hrad : ∀ y ∈ C.box w,
                radialWordPartial B i k J₀ q w y = formalWord B i k J₀ q w y := by
              intro y hy
              exact radialWordPartial_eq C hik hk J₀ hq0 hqw le_rfl hy
            have hjetEq := complexProfileJet_congr hU hrad word _
              (zeroPos_mem_box C hz w)
            change ‖complexProfileJet word
              (radialWordPartial B i k J₀ q w) (zeroPositiveArguments S z)‖ ≤ _
            rw [hjetEq]
            calc
              _ ≤ (J₀ : ℝ) * formalConst C * errorBase C ^ J₀ * (J₀.factorial : ℝ) *
                  w ^ betaBar * w ^ length := hFraw
              _ = F * (w ^ β * w ^ length) := by
                dsimp [F, β]
                ring
              _ = F * w ^ (β + (length : ℝ)) := by rw [hprod]
              _ ≤ F * w ^ P := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hw1 hPβ) hF0
          calc
            _ = ‖(infiniteValue T i k word q w z -
                formalRadialWordJet B i k J₀ word q w z) +
                  formalRadialWordJet B i k J₀ word q w z‖ := by congr 1 <;> ring
            _ ≤ _ := norm_add_le _ _
            _ ≤ Kenv * w ^ P + F * w ^ P := add_le_add hEnvBound hFbound
            _ = (Kenv + F) * w ^ P := by ring
        let W : ℝ := (D : ℝ) *
            ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)|
        let E : ℝ := ∑ a : Fin length, |(A.degree a : ℝ)|
        have hW0 : 0 ≤ W := by
          dsimp [W]
          positivity
        have hE0 : 0 ≤ E := by
          dsimp [E]
          positivity
        let H : ℝ := R₀ ^ E * 2 ^ D * T.constant * (R₀ ^ W * (Kprev * R₀ ^ P))
        have hH0 : 0 ≤ H := by
          dsimp [H]
          positivity [T.constant_positive, hKprev, hR₀1, hE0, hW0, hP]
        have hq0_of : ∀ {q : ℝ}, C.threshold < q → 0 < q := by
          intro q hq
          linarith [C.threshold_large]
        have hderBound : ∀ (word : List (Fin (S.count + 1 + p))) (q t : ℝ)
            (z : ComplexSpace (S.count + 1 + p)), word.length ≤ D → C.threshold < q →
            q ≤ t → t ≤ R₀ → z ∈ C.zeroProfileBox →
            ‖infiniteWordDerivative A T.value (infiniteValue T) e k word q t z‖ ≤ H := by
          intro word q t z hword hq hqt htR hz
          have hq1 : 1 ≤ q := by linarith [C.threshold_large]
          have ht1 : 1 ≤ t := hq1.trans hqt
          have ht0 : 0 < t := by linarith
          have htR₀ : t ≤ R₀ := htR
          have hsumW : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
              (radialJetWeight S word' : ℝ) ≤ W := by
            intro word' hword'
            dsimp [W]
            have hwt := radialJetWeight_le_card (S := S) (p := p) word'
            have hweights : 0 ≤ ∑ a : Fin (S.count + 1),
                |(additiveSlowWeight S a : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            calc
              (radialJetWeight S word' : ℝ) ≤ (word'.length : ℝ) *
                  ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| := hwt
              _ ≤ (D : ℝ) * ∑ a : Fin (S.count + 1),
                  |(additiveSlowWeight S a : ℝ)| :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hword') hweights
          have hdegree : (A.degree e : ℝ) - 1 ≤ E := by
            dsimp [E]
            have := degree_le_sum (A := A) e
            linarith
          have hrad : t ^ ((A.degree e : ℝ) - 1) ≤ R₀ ^ E :=
            rpow_le_of_bounded ht1 htR₀ hdegree hE0
          have hterms : ∀ s : Finset (Fin word.length), s ∈
              (Finset.univ : Finset (Fin word.length)).powerset →
              ‖T.value q e (selectedJetWord word s) t z *
                infiniteValue T (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z‖ ≤
                (T.constant * R₀ ^ W) * (Kprev * R₀ ^ P) := by
            intro s _
            have hsel : (selectedJetWord word s).length ≤ D :=
              (selectedJetWord_length_le word s).trans hword
            have hcomp : (selectedJetWord word (Finset.univ \ s)).length ≤ D :=
              (selectedJetWord_length_le word (Finset.univ \ s)).trans hword
            have hweight := hsumW (selectedJetWord word s) hsel
            have hcoeff := T.bounded q e (selectedJetWord word s) t z hq hsel hqt hz
            have hcoeffPow : Real.rpow t
                (radialJetWeight S (selectedJetWord word s) : ℝ) ≤ R₀ ^ W :=
              rpow_le_of_bounded ht1 htR₀ hweight hW0
            have hcoeff' : ‖T.value q e (selectedJetWord word s) t z‖ ≤ T.constant * R₀ ^ W :=
              hcoeff.trans (mul_le_mul_of_nonneg_left hcoeffPow T.constant_positive.le)
            have hnext := hprev (selectedJetWord word (Finset.univ \ s)) q t z hcomp hq hqt hz
            have hpow : t ^ P ≤ R₀ ^ P := Real.rpow_le_rpow (by linarith) htR₀ hP
            have hnext' : ‖infiniteValue T (e.val + 1) k
                (selectedJetWord word (Finset.univ \ s)) q t z‖ ≤ Kprev * R₀ ^ P :=
              hnext.trans (mul_le_mul_of_nonneg_left hpow hKprev)
            calc
              _ = ‖T.value q e (selectedJetWord word s) t z‖ *
                  ‖infiniteValue T (e.val + 1) k
                    (selectedJetWord word (Finset.univ \ s)) q t z‖ := norm_mul _ _
              _ ≤ (T.constant * R₀ ^ W) * (Kprev * R₀ ^ P) :=
                mul_le_mul hcoeff' hnext' (norm_nonneg _) (by positivity [T.constant_positive, hR₀1, hW0, hKprev, hP])
          have hsum : ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
                T.value q e (selectedJetWord word s) t z *
                  infiniteValue T (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z‖ ≤
              2 ^ D * ((T.constant * R₀ ^ W) * (Kprev * R₀ ^ P)) := by
            have hcard : ((Finset.univ : Finset (Fin word.length)).powerset.card : ℝ) ≤ 2 ^ D := by
              rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
              exact_mod_cast (pow_le_pow_right₀ (by norm_num) hword)
            calc
              _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
                  (T.constant * R₀ ^ W) * (Kprev * R₀ ^ P) := by
                    refine (norm_sum_le _ _).trans ?_
                    exact Finset.sum_le_sum fun s hs => hterms s hs
              _ = ((Finset.univ : Finset (Fin word.length)).powerset.card : ℝ) *
                    ((T.constant * R₀ ^ W) * (Kprev * R₀ ^ P)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 2 ^ D * ((T.constant * R₀ ^ W) * (Kprev * R₀ ^ P)) := by
                    exact mul_le_mul_of_nonneg_right hcard (by
                      positivity [T.constant_positive, hR₀1, hW0, hKprev, hP])
          unfold infiniteWordDerivative
          rw [norm_mul, norm_radialPower_div ht0]
          calc
            _ ≤ R₀ ^ E * (2 ^ D * ((T.constant * R₀ ^ W) * (Kprev * R₀ ^ P))) :=
              mul_le_mul hrad hsum (by positivity) (by positivity [T.constant_positive, hR₀1, hW0, hKprev, hP])
            _ = H := by
              dsimp [H]
              ring
        refine ⟨(Kenv + F) * R₀ ^ P + H * R₀,
          by positivity [hKlarge, hH0, hR₀1, hP], ?_⟩
        intro word q w z hword hq hqw hz
        by_cases hwR₀ : R₀ ≤ w
        · have h := hlarge word q w z hword hq hqw hz hwR₀
          have hK : Kenv + F ≤ ((Kenv + F) * R₀ ^ P + H * R₀) := by
            have hpowR : 1 ≤ R₀ ^ P := Real.one_le_rpow hR₀1 hP
            have hmul := mul_le_mul_of_nonneg_left hpowR hKlarge
            have hHR : 0 ≤ H * R₀ := mul_nonneg hH0 hR₀pos.le
            calc
              Kenv + F = (Kenv + F) * 1 := by ring
              _ ≤ (Kenv + F) * R₀ ^ P := by simpa only [mul_one] using hmul
              _ ≤ (Kenv + F) * R₀ ^ P + H * R₀ := le_add_of_nonneg_right hHR
          have hwPow : 0 ≤ w ^ P := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le hR₀pos hwR₀)) P
          exact (h.trans (mul_le_mul_of_nonneg_right hK hwPow))
        · have hwLtR₀ : w < R₀ := lt_of_not_ge hwR₀
          have hqR₀ : q ≤ R₀ := hqw.trans hwLtR₀.le
          have hanchor := hlarge word q R₀ z hword hq hqR₀ hz le_rfl
          have hdata := infinite_integrand_data T e hek hk hword hq
          have hVjoint := infiniteValue_continuous_of_data T e hek hk word hword hq hdata
          have hcont := continuousOn_halfLine_slice (b := R₀) hVjoint hqw hz
          have heCont := formalJetDerivative_continuous_on C e hek hk J₀ word hq hqR₀ z hz
          have hGCont := continuousOn_halfLine_slice (b := R₀) hdata.continuous le_rfl hz
          have hderCont : ContinuousOn (fun t =>
              infiniteWordDerivative A T.value (infiniteValue T) e k word q t z) (Icc q R₀) := by
            have heq : (fun t => infiniteWordDerivative A T.value (infiniteValue T) e k word q t z) =
                fun t => infiniteIntegrand T (infiniteValue T) e k word q t z +
                  formalJetDerivative B e k J₀ word q t z := by
              funext t
              unfold infiniteIntegrand
              ring
            rw [heq]
            exact hGCont.add heCont
          have hderiv : ∀ t ∈ Ioo w R₀,
              HasDerivAt (fun s => infiniteValue T e.val k word q s z)
                (infiniteWordDerivative A T.value (infiniteValue T) e k word q t z) t := by
            intro t ht
            exact infiniteValue_derivative_of_data T e hek hk word hword hq hdata t z
              (lt_of_le_of_lt hqw ht.1) hz
          have hint : IntervalIntegrable
              (fun t => infiniteWordDerivative A T.value (infiniteValue T) e k word q t z)
              volume w R₀ :=
            (hderCont.mono (Icc_subset_Icc hqw le_rfl)).intervalIntegrable_of_Icc hwLtR₀.le
          have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hwLtR₀.le hcont hderiv hint
          have heq : infiniteValue T e.val k word q w z =
              infiniteValue T e.val k word q R₀ z -
                ∫ t in w..R₀,
                  infiniteWordDerivative A T.value (infiniteValue T) e k word q t z := by
            rw [hFTC]
            ring
          have hbound : ∀ t ∈ Ι w R₀,
              ‖infiniteWordDerivative A T.value (infiniteValue T) e k word q t z‖ ≤ H := by
            intro t ht
            rw [uIoc_of_le hwLtR₀.le] at ht
            exact hderBound word q t z hword hq (hqw.trans ht.1.le) ht.2 hz
          have hintNorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          have hw0 : 0 ≤ w := by linarith [C.threshold_large, hq, hqw]
          have habs : |R₀ - w| ≤ R₀ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hwLtR₀.le)]
            linarith
          have hsmall : ‖infiniteValue T e.val k word q w z‖ ≤
              (Kenv + F) * R₀ ^ P + H * R₀ := by
            calc
              _ = ‖infiniteValue T e.val k word q R₀ z -
                  ∫ t in w..R₀,
                    infiniteWordDerivative A T.value (infiniteValue T) e k word q t z‖ := by rw [heq]
              _ ≤ ‖infiniteValue T e.val k word q R₀ z‖ +
                  ‖∫ t in w..R₀,
                    infiniteWordDerivative A T.value (infiniteValue T) e k word q t z‖ := norm_sub_le _ _
              _ ≤ (Kenv + F) * R₀ ^ P + H * |R₀ - w| := by
                exact add_le_add hanchor hintNorm
              _ ≤ (Kenv + F) * R₀ ^ P + H * R₀ := by
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left habs hH0)
          have hw1 : 1 ≤ w := by linarith [C.threshold_large, hq, hqw]
          have hwP : 1 ≤ w ^ P := Real.one_le_rpow hw1 hP
          have hconstNonneg : 0 ≤ (Kenv + F) * R₀ ^ P + H * R₀ := by
            positivity [hKlarge, hH0, hR₀1, hP]
          calc
            _ ≤ (Kenv + F) * R₀ ^ P + H * R₀ := hsmall
            _ ≤ ((Kenv + F) * R₀ ^ P + H * R₀) * w ^ P :=
              (by simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left hwP hconstNonneg))
            _ = ((Kenv + F) * R₀ ^ P + H * R₀) * w ^ P := rfl
  have hβ : 0 ≤ betaBar (A := A) (D := D) := betaBar_nonneg (A := A) (D := D)
  let κ : (Fin (length + 1) × Fin (length + 1)) → ℝ := fun x =>
    if h : x.1.val ≤ x.2.val ∧ x.2.val ≤ length then
      Classical.choose (hpair (x.2.val - x.1.val) x.1.val x.2.val h.1 h.2 rfl)
    else 0
  have hκ0 : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases h : x.1.val ≤ x.2.val ∧ x.2.val ≤ length
    · change 0 ≤ (if h' : x.1.val ≤ x.2.val ∧ x.2.val ≤ length then
        Classical.choose (hpair (x.2.val - x.1.val) x.1.val x.2.val h'.1 h'.2 rfl) else 0)
      rw [dif_pos h]
      exact (Classical.choose_spec
        (hpair (x.2.val - x.1.val) x.1.val x.2.val h.1 h.2 rfl)).1
    · change 0 ≤ (if h' : x.1.val ≤ x.2.val ∧ x.2.val ≤ length then
        Classical.choose (hpair (x.2.val - x.1.val) x.1.val x.2.val h'.1 h'.2 rfl) else 0)
      rw [dif_neg h]
  let K : ℝ := ∑ x : Fin (length + 1) × Fin (length + 1), κ x
  have hK : 0 ≤ K := by
    dsimp [K]
    exact Finset.sum_nonneg fun x _ => hκ0 x
  refine ⟨K, P, hK, ?_⟩
  intro i k word q w z hik hk hword hq hqw hz
  have hiLt : i < length + 1 := by omega
  have hkLt : k < length + 1 := by omega
  let x : Fin (length + 1) × Fin (length + 1) := (⟨i, hiLt⟩, ⟨k, hkLt⟩)
  have hxvalid : x.1.val ≤ x.2.val ∧ x.2.val ≤ length := by
    exact ⟨hik, hk⟩
  have hpairSpec := Classical.choose_spec
    (hpair (k - i) i k hik hk rfl)
  have hκeq : κ x = Classical.choose (hpair (k - i) i k hik hk rfl) := by
    simp [κ, x, hxvalid]
  have hKpair : κ x ≤ K := by
    dsimp [K]
    exact Finset.single_le_sum (fun y hy => hκ0 y) (Finset.mem_univ x)
  have hq0 : 0 < q := by linarith [C.threshold_large, hq]
  have hw0 : 0 < w := lt_of_lt_of_le hq0 hqw
  have hbound := hpairSpec.2 word q w z hword hq hqw hz
  rw [← hκeq] at hbound
  calc
    _ ≤ κ x * w ^ P := hbound
    _ ≤ K * w ^ P := mul_le_mul_of_nonneg_right hKpair (Real.rpow_nonneg hw0.le P)

end Hilbert16.AdditiveA
