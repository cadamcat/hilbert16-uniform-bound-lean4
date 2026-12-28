import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The substitution remainder of the nonprimitive infinite jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/- Proof sketch. Each summand with `b < J`: `1 ≤ J - b` and `(J - b : ℝ) ≤ J ≤ T.cutoff * t`,
so `T.remainder q e (selectedJetWord word s) (J - b) t z` gives
`≤ T.constant^(J-b+1) (J-b)! t^(w_s - (J-b))` (word length `≤ word.length ≤ D`,
`selectedJetWord_length_le`). The other factor: pull the constant `radialPower … t` out of the jet
(`complexProfileJet_const_mul` on `C.box t`), `norm_radialPower` (`RadialSlow.lean:579`) and
`norm_jet_formalTerm_le` (`RadialBounds.lean:77`, with `R = t`, point
`zeroPositiveArguments S z ∈ C.box t` by `zeroPos_mem_box`):
`≤ t^(d' - b) · formalConst C · B.constant^(b+1) b! · t^(w_{sᶜ}) · logWeight q t ^ length`.
`‖radialPower (A.degree e) t / t‖ = t^(d_e - 1)`. Exponents add by `radialJetWeight_selected`
and `slowWordDegree_cons`: `d_e + d' + w_s + w_{sᶜ} - J - 1 = β - J - 1`. Take
`K = J · 2^D · max-over-b of the constants` (finite; e.g. bound every factorial by `J!` and
powers by `(max 1 T.constant)^(J+1)`, `(max 1 B.constant)^(J+1)`). -/
/-- The substitution remainder of the nonprimitive infinite jets in the
formal truncation of order `J` is of size `t^(β - J - 1)` up to logarithms,
below the coefficient cutoff. Source: `06-additive.tex:978–994`. -/
theorem infinite_substitution_bound (T : InfiniteRadialCoefficientJets C) (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : Fin length) k word q t z, e.val < k → k ≤ length →
      word.length ≤ D → C.threshold < q → q ≤ t → (J : ℝ) ≤ T.cutoff * t →
      z ∈ C.zeroProfileBox →
      ‖radialPower (A.degree e) t / (t : ℂ) *
        ∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          (T.value q e (selectedJetWord word s) t z -
            complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
              (zeroPositiveArguments S z)) *
          complexProfileJet (selectedJetWord word (Finset.univ \ s))
            (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
              formalTerm B (e.val + 1) k b q t x) (zeroPositiveArguments S z)‖ ≤
        K * (t ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) *
          logWeight q t ^ length) := by
  classical
  let H : ℝ := max (max T.constant B.constant) 1
  let K : ℝ := (J : ℝ) * 2 ^ D * formalConst C * H ^ (J + 2) * (J.factorial : ℝ)
  have hHT : T.constant ≤ H := by
    dsimp [H]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hHB : B.constant ≤ H := by
    dsimp [H]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hH1 : 1 ≤ H := by
    dsimp [H]
    exact le_max_right _ _
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH1
  have hFC : 0 ≤ formalConst C := formalConst_nonneg C
  have hTpos : 0 < T.constant := T.constant_positive
  have hBpos : 0 < B.constant := B.constant_positive
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  intro e k word q t z hek hk hword hq hqt hJt hz
  by_cases hJ0 : J = 0
  · subst J
    simp [K]
  · have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    have ht0 : 0 < t := hq0.trans_le hqt
    have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
    have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
    have hU := isOpen_coefBox C t
    have hy : zeroPositiveArguments S z ∈ C.box t := zeroPos_mem_box C hz t
    set d' : ℚ := slowWordDegree A.degree (e.val + 1) k with hd'
    have hlog : 0 ≤ logWeight q t ^ length :=
      pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqt)) _
    have h2D : (2 : ℝ) ^ word.length ≤ 2 ^ D :=
      pow_le_pow_right₀ (by norm_num) hword
    let M : ℝ := 2 ^ D * formalConst C * H ^ (J + 2) * (J.factorial : ℝ) *
      (t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) * logWeight q t ^ length)
    have hM0 : 0 ≤ M := by
      dsimp [M]
      have htpow : 0 ≤ t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) :=
        Real.rpow_nonneg ht0.le _
      positivity
    have hterms : ∀ b ∈ Finset.range J,
        ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          (T.value q e (selectedJetWord word s) t z -
            complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
              (zeroPositiveArguments S z)) *
          complexProfileJet (selectedJetWord word (Finset.univ \ s))
            (fun x => radialPower (d' - b) t * formalTerm B (e.val + 1) k b q t x)
            (zeroPositiveArguments S z)‖ ≤ M := by
      intro b hb
      have hbJ : b < J := Finset.mem_range.mp hb
      have hbJle : b ≤ J := Nat.le_of_lt hbJ
      have hremord : 1 ≤ J - b := by omega
      have hremcut : ((J - b : ℕ) : ℝ) ≤ T.cutoff * t := by
        have hsub : ((J - b : ℕ) : ℝ) ≤ (J : ℝ) := by
          exact_mod_cast (Nat.sub_le J b)
        exact hsub.trans hJt
      have htermAnalytic : AnalyticOnNhd ℂ (formalTerm B (e.val + 1) k b q t) (C.box t) :=
        analyticOnNhd_formalTerm C (by omega) hk b hq0 hqt le_rfl
      set Q : ℝ := formalConst C * H ^ (J + 2) * (J.factorial : ℝ) *
        (t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) * logWeight q t ^ length)
        with hQdef
      have hQ0 : 0 ≤ Q := by
        rw [hQdef]
        have hpow : 0 ≤ t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) :=
          Real.rpow_nonneg ht0.le _
        have hT0 : 0 ≤ T.constant := hTpos.le
        have hB0 : 0 ≤ B.constant := hBpos.le
        positivity
      have hpair : T.constant ^ (J - b + 1) * B.constant ^ (b + 1) ≤ H ^ (J + 2) := by
        calc T.constant ^ (J - b + 1) * B.constant ^ (b + 1)
            ≤ H ^ (J - b + 1) * H ^ (b + 1) := by
              exact mul_le_mul
                (pow_le_pow_left₀ T.constant_positive.le hHT _)
                (pow_le_pow_left₀ B.constant_positive.le hHB _)
                (by have := hBpos.le; positivity) (by positivity)
          _ = H ^ (J + 2) := by
              rw [← pow_add]
              congr 1
              omega
      have hfac : ((J - b).factorial : ℝ) * (b.factorial : ℝ) ≤ (J.factorial : ℝ) := by
        have hdiv := Nat.factorial_mul_factorial_dvd_factorial hbJle
        have hfacNat : (J - b).factorial * b.factorial ≤ J.factorial := by
          simpa [Nat.mul_comm] using Nat.le_of_dvd (Nat.factorial_pos J) hdiv
        exact_mod_cast hfacNat
      have hpoint : ∀ s : Finset (Fin word.length),
          ‖T.value q e (selectedJetWord word s) t z -
              complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                (zeroPositiveArguments S z)‖ *
            ‖complexProfileJet (selectedJetWord word (Finset.univ \ s))
              (formalTerm B (e.val + 1) k b q t) (zeroPositiveArguments S z)‖ ≤ Q := by
        intro s
        have h1 := T.remainder q e (selectedJetWord word s) (J - b) t z hq
          ((selectedJetWord_length_le word s).trans hword) hremord hremcut hqt hz
        have h2 := norm_jet_formalTerm_le C (i := e.val + 1) (k := k) (by omega) hk b
          hq0 hqt le_rfl ((selectedJetWord_length_le word (Finset.univ \ s)).trans hword) hy
        have hw := radialJetWeight_selected (S := S) (p := p) word s
        have hpowSplit :
            t ^ (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) *
              Real.rpow t ((radialJetWeight S (selectedJetWord word s) : ℝ) -
                ((J - b : ℕ) : ℝ)) =
            t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) := by
          rw [show Real.rpow t ((radialJetWeight S (selectedJetWord word s) : ℝ) -
              ((J - b : ℕ) : ℝ)) =
                t ^ ((radialJetWeight S (selectedJetWord word s) : ℝ) -
                  ((J - b : ℕ) : ℝ)) from rfl, ← Real.rpow_add ht0]
          congr 1
          have hwR : (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) +
              (radialJetWeight S (selectedJetWord word s) : ℝ) =
              (radialJetWeight S word : ℝ) := by
            calc
              _ = (radialJetWeight S (selectedJetWord word s) : ℝ) +
                  (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) := by ring
              _ = _ := by exact_mod_cast hw
          nlinarith [hwR]
        have hpow :
            t ^ ((d' - b : ℚ) : ℝ) *
              t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) =
            t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) := by
          rw [← Real.rpow_add ht0]
          congr 1
          push_cast [Nat.cast_sub hbJle]
          ring
        calc _ ≤
            (T.constant ^ (J - b + 1) * ((J - b).factorial : ℝ) *
                Real.rpow t ((radialJetWeight S (selectedJetWord word s) : ℝ) -
                  ((J - b : ℕ) : ℝ))) *
              (formalConst C * (B.constant ^ (b + 1) * (b.factorial : ℝ)) *
                (t ^ (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) *
                  logWeight q t ^ length)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by
                have hTpow : 0 ≤ T.constant ^ (J - b + 1) :=
                  pow_nonneg hTpos.le _
                have hfac0 : 0 ≤ ((J - b).factorial : ℝ) := by positivity
                have hrad : 0 ≤ Real.rpow t
                    ((radialJetWeight S (selectedJetWord word s) : ℝ) -
                      ((J - b : ℕ) : ℝ)) :=
                  Real.rpow_nonneg ht0.le _
                exact mul_nonneg (mul_nonneg hTpow hfac0) hrad)
          _ = formalConst C *
              (T.constant ^ (J - b + 1) * B.constant ^ (b + 1)) *
              (((J - b).factorial : ℝ) * (b.factorial : ℝ)) *
              ((t ^ (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) *
                Real.rpow t ((radialJetWeight S (selectedJetWord word s) : ℝ) -
                  ((J - b : ℕ) : ℝ))) * logWeight q t ^ length) := by ring
          _ = formalConst C *
              (T.constant ^ (J - b + 1) * B.constant ^ (b + 1)) *
              (((J - b).factorial : ℝ) * (b.factorial : ℝ)) *
              (t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) *
                logWeight q t ^ length) := by rw [hpowSplit]
          _ ≤ Q := by
              rw [hQdef]
              have hcomb :
                  (T.constant ^ (J - b + 1) * B.constant ^ (b + 1)) *
                    (((J - b).factorial : ℝ) * (b.factorial : ℝ)) ≤
                  H ^ (J + 2) * (J.factorial : ℝ) :=
                mul_le_mul hpair hfac (by positivity) (by positivity)
              have hE : 0 ≤ t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) *
                  logWeight q t ^ length := by
                exact mul_nonneg (Real.rpow_nonneg ht0.le _) hlog
              calc formalConst C *
                    (T.constant ^ (J - b + 1) * B.constant ^ (b + 1)) *
                    (((J - b).factorial : ℝ) * (b.factorial : ℝ)) *
                    (t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) *
                      logWeight q t ^ length)
                  = formalConst C *
                    ((T.constant ^ (J - b + 1) * B.constant ^ (b + 1)) *
                      (((J - b).factorial : ℝ) * (b.factorial : ℝ))) *
                    (t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) *
                      logWeight q t ^ length) := by ring
                _ ≤ formalConst C * (H ^ (J + 2) * (J.factorial : ℝ)) *
                    (t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) *
                      logWeight q t ^ length) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hcomb hFC) hE
                _ = Q := by rw [hQdef]; ring
      have h2D' : (2 : ℝ) ^ word.length ≤ 2 ^ D :=
        pow_le_pow_right₀ (by norm_num) hword
      have hsubset :
          ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              (T.value q e (selectedJetWord word s) t z -
                complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                  (zeroPositiveArguments S z)) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (formalTerm B (e.val + 1) k b q t) (zeroPositiveArguments S z)‖ ≤
            2 ^ D * Q := by
        calc _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              Q := by
                calc _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
                    ‖(T.value q e (selectedJetWord word s) t z -
                      complexProfileJet (selectedJetWord word s)
                        (radialSlowPartial A e (J - b) q t) (zeroPositiveArguments S z)) *
                      complexProfileJet (selectedJetWord word (Finset.univ \ s))
                        (formalTerm B (e.val + 1) k b q t) (zeroPositiveArguments S z)‖ :=
                  norm_sum_le _ _
                _ ≤ _ := Finset.sum_le_sum fun s _ => by
                  rw [norm_mul]
                  exact hpoint s
          _ = 2 ^ word.length * Q := by
              rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              ring
          _ ≤ 2 ^ D * Q := mul_le_mul_of_nonneg_right h2D' hQ0
      have hsumEq :
          (∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            (T.value q e (selectedJetWord word s) t z -
              complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                (zeroPositiveArguments S z)) *
            complexProfileJet (selectedJetWord word (Finset.univ \ s))
              (fun x => radialPower (d' - b) t * formalTerm B (e.val + 1) k b q t x)
              (zeroPositiveArguments S z)) =
          radialPower (d' - b) t *
            ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              (T.value q e (selectedJetWord word s) t z -
                complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                  (zeroPositiveArguments S z)) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (formalTerm B (e.val + 1) k b q t) (zeroPositiveArguments S z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [complexProfileJet_const_mul hU htermAnalytic _
          (selectedJetWord word (Finset.univ \ s)) (zeroPositiveArguments S z) hy]
        ring
      rw [hsumEq, norm_mul, norm_radialPower (d' - b) ht0]
      have hpowFinal :
          t ^ ((d' - b : ℚ) : ℝ) *
            t ^ ((radialJetWeight S word : ℝ) - ((J - b : ℕ) : ℝ)) =
          t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) := by
        rw [← Real.rpow_add ht0]
        congr 1
        push_cast [Nat.cast_sub hbJle]
        ring
      calc t ^ ((d' - b : ℚ) : ℝ) *
            ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              (T.value q e (selectedJetWord word s) t z -
                complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                  (zeroPositiveArguments S z)) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (formalTerm B (e.val + 1) k b q t) (zeroPositiveArguments S z)‖
          ≤ t ^ ((d' - b : ℚ) : ℝ) * (2 ^ D * Q) :=
            mul_le_mul_of_nonneg_left hsubset (Real.rpow_nonneg ht0.le _)
        _ = M := by
            rw [hQdef, show M = 2 ^ D * formalConst C * H ^ (J + 2) *
              (J.factorial : ℝ) *
              (t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) *
                logWeight q t ^ length) from rfl, ← hpowFinal]
            ring
    have hsumb :
        ‖∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          (T.value q e (selectedJetWord word s) t z -
            complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
              (zeroPositiveArguments S z)) *
          complexProfileJet (selectedJetWord word (Finset.univ \ s))
            (fun x => radialPower (d' - b) t * formalTerm B (e.val + 1) k b q t x)
            (zeroPositiveArguments S z)‖ ≤ (J : ℝ) * M := by
      calc _ ≤ ∑ b ∈ Finset.range J,
            ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              (T.value q e (selectedJetWord word s) t z -
                complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                  (zeroPositiveArguments S z)) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (fun x => radialPower (d' - b) t * formalTerm B (e.val + 1) k b q t x)
                (zeroPositiveArguments S z)‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun b hb => hterms b hb
        _ = (J : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [norm_mul, norm_radialPower_div ht0]
    have hpowFinal :
        t ^ ((A.degree e : ℝ) - 1) *
          t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) =
        t ^ ((slowWordDegree A.degree e.val k : ℝ) +
          (radialJetWeight S word : ℝ) - J - 1) := by
      rw [← Real.rpow_add ht0, slowWordDegree_cons A.degree e hek]
      congr 1
      push_cast
      ring
    calc t ^ ((A.degree e : ℝ) - 1) *
          ‖∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            (T.value q e (selectedJetWord word s) t z -
              complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
                (zeroPositiveArguments S z)) *
            complexProfileJet (selectedJetWord word (Finset.univ \ s))
              (fun x => radialPower (d' - b) t * formalTerm B (e.val + 1) k b q t x)
              (zeroPositiveArguments S z)‖
        ≤ t ^ ((A.degree e : ℝ) - 1) * ((J : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsumb (Real.rpow_nonneg ht0.le _)
      _ = K *
          (t ^ ((slowWordDegree A.degree e.val k : ℝ) +
            (radialJetWeight S word : ℝ) - J - 1) * logWeight q t ^ length) := by
          dsimp [K, M]
          calc
            _ = ((J : ℝ) * 2 ^ D * formalConst C * H ^ (J + 2) *
                (J.factorial : ℝ)) *
              ((t ^ ((A.degree e : ℝ) - 1) *
                t ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J)) *
                logWeight q t ^ length) := by ring
            _ = _ := by rw [hpowFinal]

end Hilbert16.AdditiveA
