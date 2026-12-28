import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# One-rate rooms of straightening cells with a slow center

When the slow amplitudes of the parameter center do not vanish, each slow
layer `e_s e^{β(κWt+z)}` is bounded by its center amplitude times its own
growth `e^{max(0, βκW_c)}` and a small spread factor; the fast layers are
bounded as before. Both the reassembled profiles and those without fast
layers then stay in the domain of the flat straightened factor.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives

namespace L3Setup

variable {nL nR k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The spread exponent of slow layers. -/
def slowSpread (Wc ρη slack sR : ℝ) : ℝ :=
  T.βmax * (|Wc| * slack + ρη * (1 + slack) + (sR + 2 * slack))

/-- Real part of a slow exponent. -/
theorem slow_exp_re (b κ Wc ρη slack sR βm : ℝ) (hb : |b| ≤ βm) (hκ : |κ| ≤ 1)
    (W t z : ℂ) (r0 : ℝ) (hr0 : r0 ∈ Icc (0 : ℝ) 1) (ht : ‖t - (r0 : ℂ)‖ < slack)
    (hW : ‖W - (Wc : ℂ)‖ < ρη) (hz : ‖z‖ < sR + 2 * slack) (hslack : 0 < slack) :
    ((b : ℂ) * ((κ : ℂ) * W * t + z)).re ≤
      max 0 (b * κ * Wc) + βm * (|Wc| * slack + ρη * (1 + slack) + (sR + 2 * slack)) := by
  have hβm : 0 ≤ βm := le_trans (abs_nonneg _) hb
  have ht1 : ‖t‖ ≤ 1 + slack := by
    calc ‖t‖ ≤ ‖t - (r0 : ℂ)‖ + ‖(r0 : ℂ)‖ := by
          have := norm_add_le (t - (r0 : ℂ)) (r0 : ℂ); simpa using this
      _ ≤ slack + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0.1]; linarith [hr0.2]
      _ = 1 + slack := by ring
  have e : (b : ℂ) * ((κ : ℂ) * W * t + z) =
      ((b * κ * Wc * r0 : ℝ) : ℂ) + ((b : ℂ) * ((κ : ℂ) * (Wc : ℂ) * (t - (r0 : ℂ)) +
        (κ : ℂ) * (W - (Wc : ℂ)) * t + z)) := by push_cast; ring
  rw [e, Complex.add_re, Complex.ofReal_re]
  have h1 : b * κ * Wc * r0 ≤ max 0 (b * κ * Wc) := by
    rcases le_total 0 (b * κ * Wc) with h | h
    · rw [max_eq_right h]; nlinarith [hr0.1, hr0.2]
    · rw [max_eq_left h]; nlinarith [hr0.1, hr0.2]
  have h2 : ((b : ℂ) * ((κ : ℂ) * (Wc : ℂ) * (t - (r0 : ℂ)) + (κ : ℂ) * (W - (Wc : ℂ)) * t + z)).re ≤
      βm * (|Wc| * slack + ρη * (1 + slack) + (sR + 2 * slack)) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul hb ?_ (norm_nonneg _) hβm
    have hk : ‖(κ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hκ
    have a1 : ‖(κ : ℂ) * (Wc : ℂ) * (t - (r0 : ℂ))‖ ≤ |Wc| * slack := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |κ| * |Wc| ≤ 1 * |Wc| := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
      have h2 := mul_le_mul h1 ht.le (norm_nonneg _) (by positivity)
      linarith
    have a2 : ‖(κ : ℂ) * (W - (Wc : ℂ)) * t‖ ≤ ρη * (1 + slack) := by
      rw [norm_mul, norm_mul]
      have h1 : ‖(κ : ℂ)‖ * ‖W - (Wc : ℂ)‖ ≤ 1 * ρη :=
        mul_le_mul hk hW.le (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul h1 ht1 (norm_nonneg _) (by linarith [norm_nonneg (W - (Wc : ℂ))])
      linarith
    calc ‖(κ : ℂ) * (Wc : ℂ) * (t - (r0 : ℂ)) + (κ : ℂ) * (W - (Wc : ℂ)) * t + z‖
        ≤ ‖(κ : ℂ) * (Wc : ℂ) * (t - (r0 : ℂ))‖ + ‖(κ : ℂ) * (W - (Wc : ℂ)) * t‖ + ‖z‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ |Wc| * slack + ρη * (1 + slack) + (sR + 2 * slack) := by linarith [hz.le]
  linarith

/-- Refined one-rate room with a slow center. -/
theorem layer_room_mem2 (I : LogLayerIdx nL nR S0.card r)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = T.β j) (hκ : |(I.κ : ℝ)| ≤ 1)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc Wc : ℝ) (esc : Space S0.card)
    (Amax : ℝ) (hA : 0 < Amax) (Da : ℕ) (sR slack ρη ρX : ℝ) (hρη : ρη ≤ T.δ / 4)
    (hAmax : |pc| + ρη ≤ Amax)
    (hfast : ρX * Real.exp (T.layerExp Wc ρη slack sR) ≤ T.rF)
    (hslow : ∀ s, (|esc s| + ρη) * Real.exp (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) *
      (I.κ : ℝ) * Wc) + T.slowSpread Wc ρη slack sR) < T.r0)
    (t z : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR)
    (η : ComplexSpace (layerParDim k S0.card))
    (ht : ∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < slack) (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX)
    (hz : ‖z - ((0 : ℝ) : ℂ)‖ < sR + 2 * slack)
    (hη : ‖η - complexify (layerPar o0r pc esc Wc)‖ < ρη) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ (logLayerField I T.flatField Da Amax hA).domain := by
  set w := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η with hw
  have hηc : ∀ l, ‖η l - (((layerPar o0r pc esc Wc) l : ℝ) : ℂ)‖ < ρη :=
    fun l => lt_of_le_of_lt (norm_le_pi_norm (η - complexify (layerPar o0r pc esc Wc)) l) hη
  have hρη0 : 0 < ρη := lt_of_le_of_lt (norm_nonneg _) hη
  have hβnn := T.βmax_nonneg
  obtain ⟨r0', hr0', htr⟩ := ht
  have hslack : 0 < slack := lt_of_le_of_lt (norm_nonneg _) htr
  have ht1 : ‖t‖ ≤ 1 + slack := by
    calc ‖t‖ ≤ ‖t - (r0' : ℂ)‖ + ‖(r0' : ℂ)‖ := by
          have := norm_add_le (t - (r0' : ℂ)) (r0' : ℂ); simpa using this
      _ ≤ slack + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0'.1]; linarith [hr0'.2]
      _ = 1 + slack := by ring
  have ht2 : ‖1 - t‖ ≤ 1 + slack := by
    calc ‖1 - t‖ = ‖((1 - r0' : ℝ) : ℂ) - (t - (r0' : ℂ))‖ := by push_cast; ring_nf
      _ ≤ ‖((1 - r0' : ℝ) : ℂ)‖ + ‖t - (r0' : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + slack := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr0'.2])]
          linarith [hr0'.1]
  have hz' : ‖z‖ < sR + 2 * slack := by simpa using hz
  have hWm : ‖llW nL nR S0.card k w - (Wc : ℂ)‖ < ρη := by
    rw [hw, llW_append]
    have h := hηc (Fin.last _)
    rwa [layerPar_W] at h
  have hW : ‖llW nL nR S0.card k w‖ ≤ |Wc| + ρη := by
    calc ‖llW nL nR S0.card k w‖ ≤ ‖llW nL nR S0.card k w - (Wc : ℂ)‖ + ‖(Wc : ℂ)‖ := by
          have := norm_add_le (llW nL nR S0.card k w - (Wc : ℂ)) (Wc : ℂ); simpa using this
      _ ≤ |Wc| + ρη := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hT : llT nL nR S0.card k w = t := by rw [hw, llT_append]
  have hZ : llZ nL nR S0.card k w = z := by rw [hw, llZ_append]
  have hkap : ‖(I.κ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]; exact hκ
  have hκW : ‖(I.κ : ℂ) * llW nL nR S0.card k w‖ ≤ |Wc| + ρη := by
    rw [norm_mul]
    calc ‖(I.κ : ℂ)‖ * ‖llW nL nR S0.card k w‖ ≤ 1 * (|Wc| + ρη) :=
          mul_le_mul hkap hW (norm_nonneg _) zero_le_one
      _ = |Wc| + ρη := one_mul _
  have hexpF : ∀ (j : Fin r) (u : ℂ),
      ‖u‖ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) →
      ‖Complex.exp ((I.β j : ℂ) * u)‖ ≤ Real.exp (T.layerExp Wc ρη slack sR) := by
    intro j u hu
    have h1 := norm_cexp_le ((I.β j : ℚ) : ℝ) u
    simp only [Complex.ofReal_ratCast] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [hβI]
    exact mul_le_mul (T.β_le j) hu (norm_nonneg _) hβnn
  have hu1 : ‖(I.κ : ℂ) * llW nL nR S0.card k w * llT nL nR S0.card k w +
      llZ nL nR S0.card k w‖ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) := by
    rw [hT, hZ]
    calc _ ≤ ‖(I.κ : ℂ) * llW nL nR S0.card k w * t‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hκW ht1 (norm_nonneg _) (by positivity)) hz'.le
  have hu2 : ‖-((I.κ : ℂ) * llW nL nR S0.card k w * (1 - llT nL nR S0.card k w)) +
      llZ nL nR S0.card k w‖ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) := by
    rw [hT, hZ]
    calc _ ≤ ‖-((I.κ : ℂ) * llW nL nR S0.card k w * (1 - t))‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) := by
          rw [norm_neg, norm_mul]
          exact add_le_add (mul_le_mul hκW ht2 (norm_nonneg _) (by positivity)) hz'.le
  -- slow layers
  have hslowB : ∀ s, ‖llS nL nR S0.card k w s * Complex.exp
      ((I.β (I.τ (.inr (.inr s))) : ℂ) * ((I.κ : ℂ) * llW nL nR S0.card k w *
        llT nL nR S0.card k w + llZ nL nR S0.card k w))‖ < T.r0 := by
    intro s
    have hS : ‖llS nL nR S0.card k w s‖ < |esc s| + ρη := by
      rw [hw, llS_append]
      have h := hηc (Fin.castSucc (Fin.natAdd (k + 1) s))
      rw [layerPar_s] at h
      calc ‖η (Fin.castSucc (Fin.natAdd (k + 1) s))‖ ≤
            ‖η (Fin.castSucc (Fin.natAdd (k + 1) s)) - (esc s : ℂ)‖ + ‖(esc s : ℂ)‖ := by
            have := norm_add_le (η (Fin.castSucc (Fin.natAdd (k + 1) s)) - (esc s : ℂ))
              (esc s : ℂ)
            simpa using this
        _ < ρη + |esc s| := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact add_lt_add_of_lt_of_le h le_rfl
        _ = |esc s| + ρη := by ring
    have hre := slow_exp_re ((I.β (I.τ (.inr (.inr s))) : ℚ) : ℝ) ((I.κ : ℚ) : ℝ) Wc ρη slack sR
      T.βmax (by rw [hβI]; exact T.β_le _) hκ (llW nL nR S0.card k w) (llT nL nR S0.card k w)
      (llZ nL nR S0.card k w) r0' hr0' (by rw [hT]; exact htr) hWm (by rw [hZ]; exact hz') hslack
    rw [norm_mul, Complex.norm_exp]
    have hex : Real.exp ((((I.β (I.τ (.inr (.inr s))) : ℚ) : ℝ) : ℂ) *
        ((((I.κ : ℚ) : ℝ) : ℂ) * llW nL nR S0.card k w * llT nL nR S0.card k w +
          llZ nL nR S0.card k w)).re ≤ Real.exp (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) *
        (I.κ : ℝ) * Wc) + T.slowSpread Wc ρη slack sR) := Real.exp_le_exp.mpr hre
    simp only [Complex.ofReal_ratCast] at hex
    calc ‖llS nL nR S0.card k w s‖ * Real.exp ((I.β (I.τ (.inr (.inr s))) : ℂ) *
          ((I.κ : ℂ) * llW nL nR S0.card k w * llT nL nR S0.card k w +
            llZ nL nR S0.card k w)).re
        ≤ (|esc s| + ρη) * Real.exp (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) *
          (I.κ : ℝ) * Wc) + T.slowSpread Wc ρη slack sR) :=
          mul_le_mul hS.le hex (Real.exp_pos _).le (by positivity)
      _ < T.r0 := hslow s
  have hord : ‖llOrd nL nR S0.card k w - T.o0‖ < T.δ / 2 := by
    have h1 : ‖llOrd nL nR S0.card k w - complexify o0r‖ < ρη := by
      rw [hw, llOrd_append]
      refine (pi_norm_lt_iff hρη0).mpr fun i => ?_
      have := hηc (Fin.castSucc (Fin.castAdd S0.card (Fin.castSucc i)))
      rw [layerPar_ord] at this
      simpa [complexify] using this
    calc ‖llOrd nL nR S0.card k w - T.o0‖ ≤
          ‖llOrd nL nR S0.card k w - complexify o0r‖ + ‖complexify o0r - T.o0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < T.δ / 2 := by linarith
  -- membership of profile vectors
  have hmem : ∀ Y : ComplexSpace r, ‖slowRestrict S0 Y‖ < T.r0 → (∀ j ∉ S0, ‖Y j‖ < T.rF) →
      Fin.append (Fin.append (llOrd nL nR S0.card k w) Y) (fun _ : Fin 1 => (0 : ℂ)) ∈ T.dom := by
    intro Y hYs hYf
    refine ⟨?_, ?_, ?_⟩
    · show ‖wo _ - T.o0‖ < T.δ / 2
      rw [wo_append]; exact hord
    · show ‖slowRestrict S0 (wy _)‖ < T.r0
      rw [wy_append]; exact hYs
    · intro j hj
      show ‖wy _ j‖ < T.rF
      rw [wy_append]; exact hYf j hj
  have hslowR : ∀ Y : ComplexSpace r, (∀ s, Y (I.τ (.inr (.inr s))) =
      llS nL nR S0.card k w s * Complex.exp ((I.β (I.τ (.inr (.inr s))) : ℂ) *
        ((I.κ : ℂ) * llW nL nR S0.card k w * llT nL nR S0.card k w + llZ nL nR S0.card k w))) →
      ‖slowRestrict S0 Y‖ < T.r0 := by
    intro Y hY
    rw [pi_norm_lt_iff T.r0_pos]
    intro s
    simp only [slowRestrict]
    rw [← hτs s, hY s]
    exact hslowB s
  have hτinv : ∀ s, I.τ.symm (I.τ (.inr (.inr s))) = .inr (.inr s) := fun s => by simp
  have hfastj : ∀ j ∉ S0, (∃ i, I.τ.symm j = .inl i) ∨ (∃ i, I.τ.symm j = .inr (.inl i)) := by
    intro j hj
    rcases hτ : I.τ.symm j with i | i | s
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exfalso; apply hj
      have : I.τ (.inr (.inr s)) = j := by rw [← hτ]; simp
      rw [hτs] at this; rw [← this]; exact (S0.orderIsoOfFin rfl s).2
  refine ⟨?_, ?_, ?_⟩
  · show ‖llP nL nR S0.card k w‖ < Amax
    rw [hw, llP_append]
    have h := hηc (Fin.castSucc (Fin.castAdd S0.card (Fin.last k)))
    rw [layerPar_p] at h
    calc ‖η (Fin.castSucc (Fin.castAdd S0.card (Fin.last k)))‖ ≤
          ‖η (Fin.castSucc (Fin.castAdd S0.card (Fin.last k))) - (pc : ℂ)‖ + ‖(pc : ℂ)‖ := by
          have := norm_add_le (η (Fin.castSucc (Fin.castAdd S0.card (Fin.last k))) - (pc : ℂ))
            (pc : ℂ)
          simpa using this
      _ < ρη + |pc| := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact add_lt_add_of_lt_of_le h le_rfl
      _ ≤ Amax := by linarith
  · show llArgs I w ∈ T.dom
    refine hmem _ (hslowR _ fun s => by simp only [llProfiles, hτinv]) ?_
    intro j hj
    rcases hfastj j hj with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp only [llProfiles, hi, norm_mul]
      have hEi : ‖llE nL nR S0.card k w i‖ < ρX := by
        rw [hw, llE_append]; exact lt_of_le_of_lt (norm_le_pi_norm E i) hE
      calc _ ≤ ‖llE nL nR S0.card k w i‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexpF j _ hu1) (norm_nonneg _)
        _ < ρX * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_lt_mul_of_pos_right hEi (Real.exp_pos _)
        _ ≤ T.rF := hfast
    · simp only [llProfiles, hi, norm_mul]
      have hHi : ‖llH nL nR S0.card k w i‖ < ρX := by
        rw [hw, llH_append]; exact lt_of_le_of_lt (norm_le_pi_norm H i) hH
      calc _ ≤ ‖llH nL nR S0.card k w i‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexpF j _ hu2) (norm_nonneg _)
        _ < ρX * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_lt_mul_of_pos_right hHi (Real.exp_pos _)
        _ ≤ T.rF := hfast
  · show llArgs0 I w ∈ T.dom
    refine hmem _ (hslowR _ fun s => by simp only [llProfiles0, hτinv]) ?_
    intro j hj
    rcases hfastj j hj with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp only [llProfiles0, hi, norm_zero]; exact T.rF_pos
    · simp only [llProfiles0, hi, norm_zero]; exact T.rF_pos

#print axioms layer_room_mem2

/-- One-rate data of a straightening cell with a slow center. -/
def layerData2 (I : LogLayerIdx nL nR S0.card r)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = T.β j) (hκ : |(I.κ : ℝ)| ≤ 1)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (wL : Fin nL → ℕ) (wL_pos : ∀ i, 0 < wL i) (wR : Fin nR → ℕ) (wR_pos : ∀ i, 0 < wR i)
    (Da : ℕ) (Da_pos : 0 < Da)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc Wc : ℝ) (esc : Space S0.card)
    (Amax : ℝ) (hA : 0 < Amax) (sR : ℝ) (hsR : 0 < sR) (slack : ℝ) (hslack : 0 < slack)
    (ρη : ℝ) (hρη0 : 0 < ρη) (hρη : ρη ≤ T.δ / 4) (hAmax : |pc| + ρη ≤ Amax)
    (ρX : ℝ) (hρX0 : 0 < ρX) (hfast : ρX * Real.exp (T.layerExp Wc ρη slack sR) ≤ T.rF)
    (hslow : ∀ s, (|esc s| + ρη) * Real.exp (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) *
      (I.κ : ℝ) * Wc) + T.slowSpread Wc ρη slack sR) < T.r0) :
    LogLayerData nL nR S0.card r k where
  I := I
  wL := wL
  wL_pos := wL_pos
  wR := wR
  wR_pos := wR_pos
  Da := Da
  Da_pos := Da_pos
  factor := T.flatField
  Amax := Amax
  Amax_pos := hA
  stateRadius := sR
  stateRadius_pos := hsR
  slack := slack
  slack_pos := hslack
  parameterCenter := layerPar o0r pc esc Wc
  parameterRadius := ρη
  parameterRadius_pos := hρη0
  profileRadius := ρX
  profileRadius_pos := hρX0
  room := fun t z E H η ht hE hH hz hη =>
    T.layer_room_mem2 I hβI hκ hτs o0r ho0r pc Wc esc Amax hA Da sR slack ρη ρX hρη hAmax
      hfast hslow t z E H η ht hE hH hz hη

#print axioms layerData2

end L3Setup

end Hilbert16.TerminalAnnuli
