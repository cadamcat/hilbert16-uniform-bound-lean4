import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-! # Vertical segments through consecutive angular rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every point between the real ray and a nonnegative-height room point
belongs to a room at or before that point's band. -/
theorem vertical_segment_covered (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) (hheight : 0 ≤ signedHeight sign z) :
    ∀ v ∈ Icc (0 : ℝ) (signedHeight sign z),
      ∃ l : Fin m, l ≤ j ∧ atHeight sign z.re v ∈ (G.room sign l).domain := by
  have main : ∀ d : ℕ, ∀ (j : Fin m), j.val = d → ∀ (z : ℂ),
      z ∈ (G.room sign j).domain → 0 ≤ signedHeight sign z →
      ∀ v ∈ Icc (0 : ℝ) (signedHeight sign z),
        ∃ l : Fin m, l ≤ j ∧ atHeight sign z.re v ∈ (G.room sign l).domain := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj z hz _ v hv
      have hu : G.commonStart < z.re := by simpa only [G.common_start] using hz.1
      by_cases hlow : (G.room sign j).lower z.re < v
      · exact ⟨j, le_rfl, (atHeight_mem_band_iff _ _ _).mpr
          ⟨hz.1, hlow, hv.2.trans_lt hz.2.2⟩⟩
      · have hjpos : 0 < j.val := by
          by_contra h
          have hj0 : j.val = 0 := by omega
          have hray := G.root_ray j hj0 sign z.re hz.1
          have hzero : (G.room sign j).lower z.re < 0 := by
            simpa [signedHeight] using hray.2.1
          exact hlow (hzero.trans_le hv.1)
        let p : Fin m := ⟨j.val - 1, by omega⟩
        have hpstart : (G.room sign p).start < z.re := by rw [G.common_start]; exact hu
        have hgood := good_height_mem_band (G.room sign p) hpstart
        have henter : (G.room sign j).lower z.re =
            (G.room sign p).good z.re - (G.room sign p).collarWidth z.re :=
          G.entering_boundary sign j hjpos z.re hu
        have hcollar := (G.room sign p).collar_positive z.re hpstart
        have hv' : v ≤ (G.room sign p).good z.re := by
          rw [not_lt] at hlow
          rw [henter] at hlow
          linarith
        obtain ⟨l, hlp, hl⟩ := ih p.val (by dsimp [p]; omega) p rfl
          (atHeight sign z.re ((G.room sign p).good z.re)) hgood
          (by rw [signedHeight_atHeight]; exact ((G.room sign p).collar_small _ hpstart).1.le)
          v (by
            change 0 ≤ v ∧ v ≤ signedHeight sign (atHeight sign z.re ((G.room sign p).good z.re))
            rw [signedHeight_atHeight]
            exact ⟨hv.1, hv'⟩)
        refine ⟨l, hlp.trans ?_, ?_⟩
        · show p.val ≤ j.val
          dsimp [p]
          omega
        · simpa only [atHeight_re] using hl
  exact main j.val j rfl z hz hheight

end Hilbert16.OneRateLayers.PrefixLeadModulus
