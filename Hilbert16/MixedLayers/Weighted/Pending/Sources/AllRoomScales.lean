import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.PreviousRoomCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RetainedScales
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation
/-! # All containing-room scales at a cutoff source -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Every retained scale of every containing room has negligible loss against the same
valid cutoff cost. Source: `04-calculus.tex:455–489`. -/
theorem all_room_scale_loss (E : FlagChartExtension D)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (r : Fin m) (hr : r ∉ Set.range F.freeNode) (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H => ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
      ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
            δ * mechanismCost E r cos ((T.test i).input z) + K := by
  let η : ℝ := δ / 8
  have hη : 0 < η := div_pos hδ (by norm_num)
  obtain ⟨Kc, Hc, hHc, hcurrent⟩ := current_cost_small E T hrooms r hr η hη
  obtain ⟨Kp, Hp, hHp, hprevious⟩ := previous_room_cost_small E T hrooms
    (by have := r.isLt; omega) η hη
  obtain ⟨Hr, hHr, hret⟩ := retained_scale_bounds E T hrooms
  obtain ⟨Hs, hHs, hsep⟩ := chart_roomSeparation E T hrooms
  let H₀ : RateThreshold m :=
    ⟨((Hc.comparisons ++ Hp.comparisons) ++ Hr.comparisons) ++ Hs.comparisons⟩
  refine ⟨max Kc (max Kp 3), H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hHc e he
    · exact hHp e he
    · exact hHr e he
    · exact hHs e he
  · intro K H hK hH i sign j z hrj hbefore hz hready cos hc sign' j' l hjl hz'
    have hKc : Kc ≤ K := (le_max_left _ _).trans hK
    have hKp : Kp ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
    have hK3 : 3 ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
    have hkeepc : ∀ e ∈ Hc.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hH e (by simp only [H₀, List.mem_append]; exact Or.inl (Or.inl (Or.inl he)))
    have hkeepp : ∀ e ∈ Hp.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hH e (by simp only [H₀, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
    have hkeepr : ∀ e ∈ Hr.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hH e (by simp only [H₀, List.mem_append]; exact Or.inl (Or.inr he))
    have hkeeps : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hH e (by simp only [H₀, List.mem_append]; exact Or.inr he)
    have hjpos : 0 < j.val := by have := Fin.lt_def.mp hrj; omega
    obtain ⟨hsign, hindex⟩ := hsep H hkeeps i sign sign' j j' hjpos z hz hz' hready
    subst sign'
    let cost := mechanismCost E r cos ((T.test i).input z)
    have hcost : 0 ≤ cost := (mechanismCost_positive E (T.test i) (hrooms i) hz r cos hc).le
    have hown := (hret H hkeepr i sign j' l hjl z hz' hready).2
    have hcurrent_source := hcurrent K H hKc hkeepc i sign j z hrj hbefore hz hready cos hc
    by_cases hjj' : j ≤ j'
    · have hsource := (hret H hkeepr i sign j j' hjj' z hz hready).2
      have heq : ((T.test i).geometry.determination sign j').scale j' z =
          ((T.test i).geometry.determination sign j).scale j' z := by
        rw [← flagScales_input_eq_scale E (T.test i) hz' ((hrooms i).1 sign j' z hz') j',
          ← flagScales_input_eq_scale E (T.test i) hz ((hrooms i).1 sign j z hz) j']
      have hlog : 0 ≤ logPlusNorm (((T.test i).geometry.determination sign j).scale j' z) :=
        Real.log_nonneg (le_max_left _ _)
      rw [heq] at hown
      have hre := le_abs_self (((T.test i).geometry.determination sign j).scale j' z).re
      have hpay : 4 * η * cost ≤ δ * cost := by
        dsimp [η]
        nlinarith [mul_nonneg hδ.le hcost]
      dsimp only [cost] at hpay
      linarith
    · have hj'j : j' < j := lt_of_not_ge hjj'
      have hrj' : r ≤ j' := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hrj
        omega)
      have hsmall : (((T.test i).geometry.determination sign j').scale j' z).re ≤ η * cost := by
        rcases lt_or_eq_of_le hrj' with hrj' | rfl
        · have hbefore' : ∀ x, x < j' → F.coefficient r x = 0 :=
            fun x hx => hbefore x (hx.trans hj'j)
          have hc' : ∀ x, cos = some x → j' ≤ x :=
            fun x hx => hj'j.le.trans (hc x hx)
          exact hcurrent K H hKc hkeepc i sign j' z hrj' hbefore' hz' hready cos hc'
        · have hprev : r.val + 1 = j.val := by
            have := Fin.lt_def.mp hj'j
            omega
          exact hprevious K H hKp hkeepp i sign r j z hprev hz hz' hready cos hc
      have hpay : 2 * η * cost ≤ δ * cost := by
        dsimp [η]
        nlinarith [mul_nonneg hδ.le hcost]
      dsimp only [cost] at hsmall hpay
      linarith

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
