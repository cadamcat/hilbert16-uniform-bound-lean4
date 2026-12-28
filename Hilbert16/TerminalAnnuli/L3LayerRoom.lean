import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# The one-rate room of a straightening cell

With an ordinary center at the cell center, a bounded clock ratio and small
fast and slow amplitudes, the reassembled one-rate profiles stay in the
domain of the (flat) straightened factor, both with and without the fast
layers.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives

namespace L3Setup

variable {nL nR k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The exponent bound of the one-rate room. -/
def layerExp (Wc ρη slack sR : ℝ) : ℝ :=
  T.βmax * ((|Wc| + ρη) * (1 + slack) + (sR + 2 * slack))

theorem layer_room_mem (I : LogLayerIdx nL nR S0.card r)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = T.β j) (hκ : |(I.κ : ℝ)| ≤ 1)
    (o0r : Space k) (ho0r : complexify o0r = T.o0) (pc Wc : ℝ) (Amax : ℝ) (hA : 0 < Amax)
    (Da : ℕ) (sR slack ρη ρX : ℝ) (hρη : ρη ≤ T.δ / 2) (hAmax : |pc| + ρη ≤ Amax)
    (hρX : max ρX ρη * Real.exp (T.layerExp Wc ρη slack sR) ≤ min T.r0 T.rF)
    (t z : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR)
    (η : ComplexSpace (layerParDim k S0.card))
    (ht : ∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < slack) (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX)
    (hz : ‖z - ((0 : ℝ) : ℂ)‖ < sR + 2 * slack)
    (hη : ‖η - complexify (layerPar o0r pc (0 : Space S0.card) Wc)‖ < ρη) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ (logLayerField I T.flatField Da Amax hA).domain := by
  set w := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η with hw
  have hηc : ∀ l, ‖η l - (((layerPar o0r pc (0 : Space S0.card) Wc) l : ℝ) : ℂ)‖ < ρη :=
    fun l => lt_of_le_of_lt (norm_le_pi_norm
      (η - complexify (layerPar o0r pc (0 : Space S0.card) Wc)) l) hη
  have hρη0 : 0 < ρη := lt_of_le_of_lt (norm_nonneg _) hη
  have hβnn := T.βmax_nonneg
  -- scalar bounds
  obtain ⟨r0', hr0', htr⟩ := ht
  have hslack : 0 < slack := lt_of_le_of_lt (norm_nonneg _) htr
  have ht1 : ‖t‖ ≤ 1 + slack := by
    calc ‖t‖ ≤ ‖t - (r0' : ℂ)‖ + ‖(r0' : ℂ)‖ := by
          have := norm_add_le (t - (r0' : ℂ)) (r0' : ℂ); simpa using this
      _ ≤ slack + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0'.1]
          linarith [hr0'.2]
      _ = 1 + slack := by ring
  have ht2 : ‖1 - t‖ ≤ 1 + slack := by
    calc ‖1 - t‖ = ‖((1 - r0' : ℝ) : ℂ) - (t - (r0' : ℂ))‖ := by push_cast; ring_nf
      _ ≤ ‖((1 - r0' : ℝ) : ℂ)‖ + ‖t - (r0' : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + slack := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr0'.2])]
          linarith [hr0'.1]
  have hz' : ‖z‖ < sR + 2 * slack := by simpa using hz
  have hW : ‖llW nL nR S0.card k w‖ ≤ |Wc| + ρη := by
    rw [hw, llW_append]
    have h := hηc (Fin.last _)
    rw [layerPar_W] at h
    calc ‖η (Fin.last _)‖ ≤ ‖η (Fin.last _) - (Wc : ℂ)‖ + ‖(Wc : ℂ)‖ := by
          have := norm_add_le (η (Fin.last _) - (Wc : ℂ)) (Wc : ℂ); simpa using this
      _ ≤ ρη + |Wc| := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ = |Wc| + ρη := by ring
  have hT : llT nL nR S0.card k w = t := by rw [hw, llT_append]
  have hZ : llZ nL nR S0.card k w = z := by rw [hw, llZ_append]
  have hexp : ∀ (j : Fin r) (u : ℂ),
      ‖u‖ ≤ (|Wc| + ρη) * (1 + slack) + (sR + 2 * slack) →
      ‖Complex.exp ((I.β j : ℂ) * u)‖ ≤ Real.exp (T.layerExp Wc ρη slack sR) := by
    intro j u hu
    have h1 := norm_cexp_le ((I.β j : ℚ) : ℝ) u
    simp only [Complex.ofReal_ratCast] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [hβI]
    exact mul_le_mul (T.β_le j) hu (norm_nonneg _) hβnn
  have hκW : ‖(I.κ : ℂ) * llW nL nR S0.card k w‖ ≤ |Wc| + ρη := by
    rw [norm_mul]
    have hk : ‖(I.κ : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]; exact hκ
    calc ‖(I.κ : ℂ)‖ * ‖llW nL nR S0.card k w‖ ≤ 1 * (|Wc| + ρη) :=
          mul_le_mul hk hW (norm_nonneg _) zero_le_one
      _ = |Wc| + ρη := one_mul _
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
  have hmax : ∀ x : ℝ, x < ρX ∨ x < ρη →
      x * Real.exp (T.layerExp Wc ρη slack sR) < min T.r0 T.rF := by
    intro x hx
    refine lt_of_lt_of_le ?_ hρX
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rcases hx with h | h
    · exact lt_of_lt_of_le h (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_max_right _ _)
  have hS : ∀ s, ‖llS nL nR S0.card k w s‖ < ρη := by
    intro s
    rw [hw, llS_append]
    have h := hηc (Fin.castSucc (Fin.natAdd (k + 1) s))
    rw [layerPar_s] at h
    simpa using h
  have hprof : ∀ j, ‖llProfiles (k := k) I w j‖ < min T.r0 T.rF := by
    intro j
    rcases hτ : I.τ.symm j with i | i | s
    · simp only [llProfiles, hτ, norm_mul]
      have hEi : ‖llE nL nR S0.card k w i‖ < ρX := by
        rw [hw, llE_append]; exact lt_of_le_of_lt (norm_le_pi_norm E i) hE
      calc _ ≤ ‖llE nL nR S0.card k w i‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexp j _ hu1) (norm_nonneg _)
        _ < _ := hmax _ (Or.inl hEi)
    · simp only [llProfiles, hτ, norm_mul]
      have hHi : ‖llH nL nR S0.card k w i‖ < ρX := by
        rw [hw, llH_append]; exact lt_of_le_of_lt (norm_le_pi_norm H i) hH
      calc _ ≤ ‖llH nL nR S0.card k w i‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexp j _ hu2) (norm_nonneg _)
        _ < _ := hmax _ (Or.inl hHi)
    · simp only [llProfiles, hτ, norm_mul]
      calc _ ≤ ‖llS nL nR S0.card k w s‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexp j _ hu1) (norm_nonneg _)
        _ < _ := hmax _ (Or.inr (hS s))
  have hprof0 : ∀ j, ‖llProfiles0 (k := k) I w j‖ < min T.r0 T.rF := by
    intro j
    rcases hτ : I.τ.symm j with i | i | s
    · simp only [llProfiles0, hτ, norm_zero]; exact lt_min T.r0_pos T.rF_pos
    · simp only [llProfiles0, hτ, norm_zero]; exact lt_min T.r0_pos T.rF_pos
    · simp only [llProfiles0, hτ, norm_mul]
      calc _ ≤ ‖llS nL nR S0.card k w s‖ * Real.exp (T.layerExp Wc ρη slack sR) :=
            mul_le_mul_of_nonneg_left (hexp j _ hu1) (norm_nonneg _)
        _ < _ := hmax _ (Or.inr (hS s))
  have hord : ‖llOrd nL nR S0.card k w - T.o0‖ < T.δ / 2 := by
    rw [← ho0r, hw, llOrd_append]
    refine lt_of_lt_of_le ((pi_norm_lt_iff hρη0).mpr fun i => ?_) hρη
    have := hηc (Fin.castSucc (Fin.castAdd S0.card (Fin.castSucc i)))
    rw [layerPar_ord] at this
    simpa [complexify] using this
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
    exact l3_args_mem T _ hord _ hprof
  · show llArgs0 I w ∈ T.dom
    exact l3_args_mem T _ hord _ hprof0

#print axioms layer_room_mem

/-- The one-rate layer data of a straightening cell. -/
def layerData (I : LogLayerIdx nL nR S0.card r)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = T.β j) (hκ : |(I.κ : ℝ)| ≤ 1)
    (wL : Fin nL → ℕ) (wL_pos : ∀ i, 0 < wL i) (wR : Fin nR → ℕ) (wR_pos : ∀ i, 0 < wR i)
    (Da : ℕ) (Da_pos : 0 < Da)
    (o0r : Space k) (ho0r : complexify o0r = T.o0) (pc Wc : ℝ) (Amax : ℝ) (hA : 0 < Amax)
    (sR : ℝ) (hsR : 0 < sR) (slack : ℝ) (hslack : 0 < slack) (ρη : ℝ) (hρη0 : 0 < ρη)
    (hρη : ρη ≤ T.δ / 2) (hAmax : |pc| + ρη ≤ Amax) (ρX : ℝ) (hρX0 : 0 < ρX)
    (hρX : max ρX ρη * Real.exp (T.layerExp Wc ρη slack sR) ≤ min T.r0 T.rF) :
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
  parameterCenter := layerPar o0r pc (0 : Space S0.card) Wc
  parameterRadius := ρη
  parameterRadius_pos := hρη0
  profileRadius := ρX
  profileRadius_pos := hρX0
  room := fun t z E H η ht hE hH hz hη =>
    T.layer_room_mem I hβI hκ o0r ho0r pc Wc Amax hA Da sR slack ρη ρX hρη hAmax hρX
      t z E H η ht hE hH hz hη

#print axioms layerData

end L3Setup

end Hilbert16.TerminalAnnuli
