import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.InfiniteData
import Hilbert16.AdditiveA.Pending.FiniteJetFacts
import Hilbert16.AdditiveA.Pending.InfiniteBoundedRange
import Hilbert16.AdditiveA.Pending.InfiniteCrudeBound
import Hilbert16.AdditiveA.Pending.InfiniteFields
import Hilbert16.AdditiveA.Pending.InfiniteSoft
import Hilbert16.AdditiveA.Pending.IntervalBound
import Hilbert16.AdditiveA.Pending.OrderFacts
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
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Finite outer normalizations against the infinite anchor

At the outer anchor the finite normalization and the infinite jets differ by
less than any fixed power of the anchor: compare both with a formal
truncation of a large fixed order. Inward propagation along the triangular
equations costs fixed polynomial factors, and the nonprimitive coefficients
differ from their infinite jets by exponentially small amounts on the whole
radial path. The normalization factors are polynomial in the outer anchor,
and bounded outer anchors are a bounded range.
Source: `06-additive.tex:995–1002`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/-- Inward propagation along the subword ending at `k`: for large outer
anchors the jets of the finite triangular solutions agree with the infinite
jets on the whole radial path to any power accuracy.
Source: `06-additive.tex:995–1002`. -/
theorem infinite_propagation_depth (T : InfiniteRadialCoefficientJets C)
    (Y : NormalizedRadialPrimitives C) {k : ℕ} (hk : k ≤ length) :
    ∀ d, d ≤ k → ∀ N : ℕ, ∃ R₀ K : ℝ, 0 ≤ K ∧ ∀ word q R z w, word.length ≤ D →
      C.threshold < q → 4 * q < R → R₀ ≤ R → z ∈ C.zeroProfileBox → w ∈ Icc q R →
      ‖complexProfileJet word (radialValue C Y.epsilon (k - d) k q R w)
          (zeroPositiveArguments S z) -
        infiniteValue T (k - d) k word q w z‖ ≤ K * (R ^ N)⁻¹
  | 0, _, N => by
    refine ⟨0, 0, le_rfl, fun word q R z w _ _ _ _ _ _ => ?_⟩
    have h1 : radialValue C Y.epsilon (k - 0) k q R w = radialWordPartial B k k 1 q R := by
      funext x; rw [Nat.sub_zero, radialValue_self, radialWordPartial_self hk le_rfl]
    rw [h1, Nat.sub_zero]
    have h2 := (infiniteOrder_facts (B := B) (D := D)).2 k 1 word q R z hk le_rfl
    unfold formalRadialWordJet at h2
    rw [h2, (infiniteValue_soft T).2.1, sub_self, norm_zero, zero_mul]
  | d + 1, hd, N => by
    have he : k - (d + 1) < length := by omega
    set e : Fin length := ⟨k - (d + 1), he⟩ with hedef
    have hek : e.val < k := by simp only [hedef]; omega
    have he1 : e.val + 1 = k - d := by simp only [hedef]; omega
    set ε := Y.epsilon with hεdef
    have hε0 : 0 < ε := Y.epsilon_positive
    have hεG : 4 * B.constant * ε ≤ 1 := Y.epsilon_optimal.le
    set nL : ℕ := ⌈betaBar (A := A) (D := D)⌉₊ + length with hnL
    obtain ⟨KV, P, hKV, hV⟩ := infinite_crude_bound T
    set nP : ℕ := ⌈|P|⌉₊ with hnP
    obtain ⟨R₁, K₁, hK₁, hIH⟩ :=
      infinite_propagation_depth T Y hk d (by omega) (N + 1 + 2 * nL)
    rw [← he1] at hIH
    set J : ℕ := infiniteOrder A D + N + nL with hJdef
    have hJ0 : infiniteOrder A D ≤ J := by omega
    have hJ1 : 1 ≤ J := le_trans (by simp [infiniteOrder]) hJ0
    obtain ⟨KE, hKE, hE⟩ := infinite_envelope T hek.le hk hJ0
    set M : ℕ := N + 1 + nL + nP with hM
    have hdec := T.decay_positive
    have hc := T.cutoff_positive
    have hT0 := T.constant_positive
    have hC0 := C.constant_positive
    have hfc := formalConst_nonneg C
    have heb := one_le_errorBase C
    set cexp : ℝ := (M.factorial : ℝ) / T.decay ^ M with hcexp
    have hcexp0 : 0 ≤ cexp := by positivity
    set Kend : ℝ := (4 / 3) * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ) + KE
      with hKend
    have hKend0 : 0 ≤ Kend := by positivity
    refine ⟨max (max R₁ 1) (max ((J : ℝ) / ε) ((J : ℝ) / T.cutoff)),
      Kend + 2 ^ D * (C.constant * K₁ + T.constant * KV * cexp), by positivity, ?_⟩
    intro word q R z w hword hq hR hR₀ hz hw
    have hq1 : 1 < q := lt_trans C.threshold_large hq
    have hqR : q < R := by linarith
    have hR1 : 1 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    have hRR₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR₀
    have hJε : (J : ℝ) ≤ ε * R := by
      have h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀
      rw [div_le_iff₀ hε0] at h; linarith
    have hJc : (J : ℝ) ≤ T.cutoff * R := by
      have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR₀
      rw [div_le_iff₀ hc] at h; linarith
    have hy : zeroPositiveArguments S z ∈ C.box R := zeroPos_mem_box C hz R
    have hpow : ∀ {x : ℝ} {n : ℕ} {t : ℝ}, 1 ≤ t → t ≤ R → x ≤ n → t ^ x ≤ R ^ n := by
      intro x n t ht htR hxn
      calc t ^ x ≤ t ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hxn
        _ = t ^ n := Real.rpow_natCast t n
        _ ≤ R ^ n := pow_le_pow_left₀ (by linarith) htR n
    have hbb : betaBar (A := A) (D := D) ≤ (⌈betaBar (A := A) (D := D)⌉₊ : ℝ) := Nat.le_ceil _
    have hlen0 : (0 : ℝ) ≤ length := Nat.cast_nonneg _
    have hnLc : (nL : ℝ) = (⌈betaBar (A := A) (D := D)⌉₊ : ℝ) + length := by
      rw [hnL]; push_cast; ring
    -- the weight of any admissible word is below `nL`
    have hwt : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
        (radialJetWeight S word' : ℝ) ≤ nL := by
      intro word' hword'
      have h := beta_le_betaBar (A := A) k k hword'
      rw [slowWordDegree_self] at h
      push_cast at h
      linarith
    -- the degree of the first letter is below `nL`
    have hdeg : (A.degree e : ℝ) ≤ nL := by
      have h := beta_le_betaBar (A := A) (D := D) e.val (e.val + 1) (word := []) (Nat.zero_le D)
      rw [slowWordDegree_cons A.degree e (Nat.lt_succ_self _), slowWordDegree_self] at h
      simp only [radialJetWeight, List.map_nil, List.sum_nil, add_zero, Rat.cast_zero,
        Rat.cast_add] at h
      linarith
    -- the exponentially small coefficient differences
    have hexp : Real.exp (-T.decay * R) ≤ cexp * (R ^ M)⁻¹ := by
      have h := Real.pow_div_factorial_le_exp (T.decay * R) (mul_nonneg hdec.le hRpos.le) M
      have hpos : 0 < (T.decay * R) ^ M / (M.factorial : ℝ) := by positivity
      rw [neg_mul, Real.exp_neg, hcexp]
      calc (Real.exp (T.decay * R))⁻¹ ≤ ((T.decay * R) ^ M / (M.factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos h
        _ = _ := by rw [mul_pow]; field_simp
    -- the function and its derivative
    have hfacts := (finite_jet_facts Y).2.2 ε e k word q R (zeroPositiveArguments S z) hek hk hq
      hR hy
    have hreg := infinite_regular T hek.le hk word hword q hq
    have hVcont : ContinuousOn (fun t => infiniteValue T e.val k word q t z) (Icc q R) :=
      hreg.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => Set.mk_mem_prod (mem_Ici.mpr ht.1) hz
    have hVeq := (infinite_fields_of_data T e hek hk hword hq
      (infinite_integrand_data T e hek hk hword hq)).2.2.1
    set G : ℝ := 2 ^ D * (R ^ nL * (C.constant * R ^ nL * (K₁ * (R ^ (N + 1 + 2 * nL))⁻¹) +
      T.constant * (cexp * (R ^ M)⁻¹) * (KV * R ^ nP))) with hG
    have hbound : ∀ t ∈ Ioo q R,
        ‖(radialPower (A.degree e) t / (t : ℂ) *
          ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            complexProfileJet (selectedJetWord word s) (C.coefficient q R e t)
                (zeroPositiveArguments S z) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (radialValue C ε (e.val + 1) k q R t) (zeroPositiveArguments S z)) -
          infiniteWordDerivative A T.value (infiniteValue T) e k word q t z‖ ≤ G := by
      intro t ht
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      have htI : t ∈ Icc q R := ⟨ht.1.le, ht.2.le⟩
      unfold infiniteWordDerivative
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
      have hrp : ‖radialPower (A.degree e) t / (t : ℂ)‖ ≤ R ^ nL := by
        rw [norm_div, norm_radialPower _ ht0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0]
        calc t ^ ((A.degree e : ℚ) : ℝ) / t ≤ t ^ ((A.degree e : ℚ) : ℝ) :=
              div_le_self (Real.rpow_nonneg ht0.le _) ht1
          _ ≤ R ^ nL := hpow ht1 ht.2.le hdeg
      have hterm : ∀ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          ‖complexProfileJet (selectedJetWord word s) (C.coefficient q R e t)
                (zeroPositiveArguments S z) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (radialValue C ε (e.val + 1) k q R t) (zeroPositiveArguments S z) -
            T.value q e (selectedJetWord word s) t z *
              infiniteValue T (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z‖ ≤
          C.constant * R ^ nL * (K₁ * (R ^ (N + 1 + 2 * nL))⁻¹) +
            T.constant * (cexp * (R ^ M)⁻¹) * (KV * R ^ nP) := by
        intro s _
        have hls : (selectedJetWord word s).length ≤ D :=
          (selectedJetWord_length_le word s).trans hword
        have hlc : (selectedJetWord word (Finset.univ \ s)).length ≤ D :=
          (selectedJetWord_length_le word _).trans hword
        set a := complexProfileJet (selectedJetWord word s) (C.coefficient q R e t)
          (zeroPositiveArguments S z)
        set b := complexProfileJet (selectedJetWord word (Finset.univ \ s))
          (radialValue C ε (e.val + 1) k q R t) (zeroPositiveArguments S z)
        set c := T.value q e (selectedJetWord word s) t z
        set v := infiniteValue T (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z
        have hsplit : a * b - c * v = a * (b - v) + (a - c) * v := by ring
        rw [hsplit]
        have ha : ‖a‖ ≤ C.constant * R ^ nL := by
          have h := C.bounded q R e (selectedJetWord word s) t (zeroPositiveArguments S z) hq hR
            hls htI hy
          calc ‖a‖ ≤ C.constant * t ^ (radialJetWeight S (selectedJetWord word s) : ℝ) := h
            _ ≤ C.constant * R ^ nL :=
              mul_le_mul_of_nonneg_left (hpow ht1 ht.2.le (hwt _ hls)) hC0.le
        have hb : ‖b - v‖ ≤ K₁ * (R ^ (N + 1 + 2 * nL))⁻¹ :=
          hIH _ q R z t hlc hq hR hRR₁ hz htI
        have hac : ‖a - c‖ ≤ T.constant * (cexp * (R ^ M)⁻¹) := by
          have h := T.finite_comparison q R e (selectedJetWord word s) t z hq hR hls htI hz
          calc ‖a - c‖ ≤ T.constant * Real.exp (-T.decay * R) := h
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp hT0.le
        have hv : ‖v‖ ≤ KV * R ^ nP := by
          have h := hV (e.val + 1) k _ q t z hek hk hlc hq ht.1.le hz
          calc ‖v‖ ≤ KV * t ^ P := h
            _ ≤ KV * R ^ nP := by
              refine mul_le_mul_of_nonneg_left (hpow ht1 ht.2.le ?_) hKV
              exact (le_abs_self P).trans (Nat.le_ceil _)
        calc _ ≤ ‖a * (b - v)‖ + ‖(a - c) * v‖ := norm_add_le _ _
          _ = ‖a‖ * ‖b - v‖ + ‖a - c‖ * ‖v‖ := by rw [norm_mul, norm_mul]
          _ ≤ _ := add_le_add (mul_le_mul ha hb (norm_nonneg _) (by positivity))
              (mul_le_mul hac hv (norm_nonneg _) (by positivity))
      have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hcard : ((2 ^ word.length : ℕ) : ℝ) ≤ 2 ^ D := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) hword
      have hX0 : 0 ≤ C.constant * R ^ nL * (K₁ * (R ^ (N + 1 + 2 * nL))⁻¹) +
          T.constant * (cexp * (R ^ M)⁻¹) * (KV * R ^ nP) := by positivity
      calc _ ≤ R ^ nL * (((2 ^ word.length : ℕ) : ℝ) *
            (C.constant * R ^ nL * (K₁ * (R ^ (N + 1 + 2 * nL))⁻¹) +
              T.constant * (cexp * (R ^ M)⁻¹) * (KV * R ^ nP))) :=
            mul_le_mul hrp hsum (norm_nonneg _) (by positivity)
        _ ≤ R ^ nL * (2 ^ D * (C.constant * R ^ nL * (K₁ * (R ^ (N + 1 + 2 * nL))⁻¹) +
              T.constant * (cexp * (R ^ M)⁻¹) * (KV * R ^ nP))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hX0) (by positivity)
        _ = G := by rw [hG]; ring
    have hmain := (interval_and_pair_facts.1 (f := fun t =>
        complexProfileJet word (radialValue C ε e.val k q R t) (zeroPositiveArguments S z) -
          infiniteValue T e.val k word q t z) hqR (hfacts.1.sub hVcont)
      (fun t ht => (hfacts.2 t ht).sub (hVeq t z ht.1 hz)) hbound) w hw
    -- the outer endpoint
    have hend : ‖complexProfileJet word (radialValue C ε e.val k q R R) (zeroPositiveArguments S z) -
        infiniteValue T e.val k word q R z‖ ≤ Kend * (R ^ N)⁻¹ := by
      have hq0 : 0 < q := by linarith
      have hsub := complexProfileJet_sub (isOpen_coefBox C R)
        ((paramAnalytic_radialValue C ε hek.le hk hq hR).analytic R ⟨hqR.le, le_rfl⟩)
        (analyticOnNhd_formalWord C hek.le hk J hq0 hqR.le le_rfl) word hy
      have hF := (finite_jet_facts Y).2.1 e.val k J word q R z hek.le hk hq hqR.le hz
      have h1 := norm_jet_radialError_outer C ε hε0 hεG hek.le hk hq hR hJ1 hJε word hword hy
      have h2 := hE word q R z hword hq hqR.le hJc hz
      have hid : complexProfileJet word (radialValue C ε e.val k q R R) (zeroPositiveArguments S z) -
          infiniteValue T e.val k word q R z =
          complexProfileJet word (radialError C ε J e.val k q R R) (zeroPositiveArguments S z) -
            (infiniteValue T e.val k word q R z - formalRadialWordJet B e.val k J word q R z) := by
        rw [show radialError C ε J e.val k q R R = fun x =>
            radialValue C ε e.val k q R R x - formalWord B e.val k J q R x from rfl, hsub, hF]
        ring
      -- the size of the weighted power
      have hlw : logWeight q R ≤ R := logWeight_le hq1.le hqR.le
      have hlw0 : 0 ≤ logWeight q R := by
        have := one_le_logWeight (by linarith : (0 : ℝ) < q) hqR.le; linarith
      have hβ := beta_le_betaBar (A := A) e.val k hword
      have hX : R ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J) *
          logWeight q R ^ length ≤ (R ^ N)⁻¹ := by
        have hJr : (J : ℝ) = (infiniteOrder A D : ℝ) + N + nL := by rw [hJdef]; push_cast; ring
        calc _ ≤ R ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J) *
              R ^ length :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlw0 hlw _)
                (Real.rpow_nonneg hRpos.le _)
          _ = R ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J +
              (length : ℝ)) := by
              rw [Real.rpow_add hRpos, Real.rpow_natCast]
          _ ≤ R ^ (-(N : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hR1
              have : (0 : ℝ) ≤ (infiniteOrder A D : ℝ) := Nat.cast_nonneg _
              rw [hJr, hnLc]; linarith
          _ = (R ^ N)⁻¹ := by rw [Real.rpow_neg hRpos.le, Real.rpow_natCast]
      rw [hid]
      have hX0 : 0 ≤ R ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) -
          J) * logWeight q R ^ length := by positivity
      calc _ ≤ ‖complexProfileJet word (radialError C ε J e.val k q R R)
              (zeroPositiveArguments S z)‖ +
            ‖infiniteValue T e.val k word q R z - formalRadialWordJet B e.val k J word q R z‖ :=
            norm_sub_le _ _
        _ ≤ Kend * (R ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) -
              J) * logWeight q R ^ length) := by
            rw [hKend]; nlinarith
        _ ≤ Kend * (R ^ N)⁻¹ := mul_le_mul_of_nonneg_left hX hKend0
    -- the interior contribution
    have hGR : G * (R - q) ≤ 2 ^ D * (C.constant * K₁ + T.constant * KV * cexp) * (R ^ N)⁻¹ := by
      have hG0 : 0 ≤ G := by rw [hG]; positivity
      have h1 : G * (R - q) ≤ G * R := mul_le_mul_of_nonneg_left (by linarith) hG0
      have h2 : G * R = 2 ^ D * (C.constant * K₁ + T.constant * KV * cexp) * (R ^ N)⁻¹ := by
        rw [hG, hM]
        have hR0 : R ≠ 0 := hRpos.ne'
        field_simp
        ring
      linarith
    show ‖complexProfileJet word (radialValue C ε e.val k q R w) (zeroPositiveArguments S z) -
        infiniteValue T e.val k word q w z‖ ≤ _
    calc _ ≤ _ := hmain
      _ ≤ Kend * (R ^ N)⁻¹ + 2 ^ D * (C.constant * K₁ + T.constant * KV * cexp) * (R ^ N)⁻¹ :=
          add_le_add hend hGR
      _ = _ := by ring

/-- For large outer anchors the jets of the finite triangular solutions at
the inner anchor agree with the infinite jets to any power accuracy.
Source: `06-additive.tex:995–1002`. -/
theorem infinite_propagation (T : InfiniteRadialCoefficientJets C)
    (Y : NormalizedRadialPrimitives C) (N : ℕ) :
    ∃ R₀ K : ℝ, 0 ≤ K ∧ ∀ i k word q R z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → 4 * q < R → R₀ ≤ R → z ∈ C.zeroProfileBox →
      ‖complexProfileJet word (radialValue C Y.epsilon i k q R q) (zeroPositiveArguments S z) -
        infiniteValue T i k word q q z‖ ≤ K * (R ^ N)⁻¹ := by
  obtain ⟨R₀, K, hK, h⟩ := interval_and_pair_facts.2 (n := length)
    (P := fun i k R₀ K => ∀ word q R z, word.length ≤ D →
      C.threshold < q → 4 * q < R → R₀ ≤ R → z ∈ C.zeroProfileBox →
      ‖complexProfileJet word (radialValue C Y.epsilon i k q R q) (zeroPositiveArguments S z) -
        infiniteValue T i k word q q z‖ ≤ K * (R ^ N)⁻¹)
    (fun i k R₀ R₁ K₀ K₁ hR hK hP word q R z hword hq hR' hR₁ hz => by
      have hRpos : 0 < R := by linarith [C.threshold_large]
      exact (hP word q R z hword hq hR' (hR.trans hR₁) hz).trans
        (mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr (pow_nonneg hRpos.le N))))
    (fun i k hik hk => by
      obtain ⟨R₀, K, hK, h⟩ := infinite_propagation_depth T Y hk (k - i) (by omega) N
      refine ⟨R₀, K, hK, fun word q R z hword hq hR hR₀ hz => ?_⟩
      have h' := h word q R z q hword hq hR hR₀ hz ⟨le_rfl, by linarith [C.threshold_large]⟩
      rwa [show k - (k - i) = i by omega] at h')
  exact ⟨R₀, K, hK, fun i k word q R z hik hk hword hq hR hR₀ hz =>
    h i k hik hk word q R z hword hq hR hR₀ hz⟩

/-- The finite outer-normalized inner jets agree with the infinite-anchor
jets to arbitrary power accuracy in the outer anchor.
Source: `06-additive.tex:995–1002`. -/
theorem infinite_replacement (T : InfiniteRadialCoefficientJets C)
    (Y : NormalizedRadialPrimitives C) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ i k word q R z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → 4 * q < R → z ∈ C.zeroProfileBox →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        (complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z) -
          infiniteValue T i k word q q z)‖ ≤ K * (R ^ N)⁻¹ := by
  obtain ⟨⟨nB, hnB⟩, hbdd⟩ := infinite_bounded_range T
  obtain ⟨R₀, K₁, hK₁, hprop⟩ := infinite_propagation T Y (N + nB)
  obtain ⟨K₂, hK₂, hK₂b⟩ := hbdd Y R₀
  have hfin := (finite_jet_facts Y).1
  set R₁ := max R₀ 1 with hR₁
  refine ⟨K₁ + K₂ * R₁ ^ N + 1, by positivity, ?_⟩
  intro i k word q R z hik hk hword hq hR hz
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hRN : 0 < R ^ N := pow_pos hRpos N
  have hK₂' : 0 ≤ K₂ * R₁ ^ N := mul_nonneg hK₂ (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) N)
  rcases le_or_gt R₀ R with hR₀ | hR₀
  · -- large outer anchors
    have hY : complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z) =
        complexProfileJet word (radialValue C Y.epsilon i k q R q) (zeroPositiveArguments S z) :=
      complexProfileJet_congr (isOpen_coefBox C R)
        (fun x hx => hfin i k q R q x hik hk hq hR ⟨le_rfl, by linarith⟩ hx) word _
        (zeroPos_mem_box C hz R)
    rw [hY, norm_mul]
    have h1 := hnB i k q R hq1.le (by linarith)
    have h2 := hprop i k word q R z hik hk hword hq hR hR₀ hz
    have hpow : R ^ nB * (K₁ * (R ^ (N + nB))⁻¹) = K₁ * (R ^ N)⁻¹ := by
      rw [pow_add]; field_simp
    calc _ ≤ R ^ nB * (K₁ * (R ^ (N + nB))⁻¹) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hRpos.le _)
      _ = K₁ * (R ^ N)⁻¹ := hpow
      _ ≤ (K₁ + K₂ * R₁ ^ N + 1) * (R ^ N)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hRN.le)
  · -- bounded outer anchors
    have h := hK₂b i k word q R z hik hk hword hq hR hR₀.le hz
    have hRR : R ^ N ≤ R₁ ^ N :=
      pow_le_pow_left₀ hRpos.le (hR₀.le.trans (le_max_left _ _)) N
    have : K₂ ≤ K₂ * R₁ ^ N * (R ^ N)⁻¹ := by
      rw [mul_assoc]
      have : 1 ≤ R₁ ^ N * (R ^ N)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hRN, one_mul]; exact hRR
      nlinarith
    calc _ ≤ K₂ := h
      _ ≤ K₂ * R₁ ^ N * (R ^ N)⁻¹ := this
      _ ≤ (K₁ + K₂ * R₁ ^ N + 1) * (R ^ N)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hRN.le)

end Hilbert16.AdditiveA
