import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.RealPoint
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastClockPartsOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastOverlapAgree
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSolution
import Hilbert16.MixedLayers.Weighted.Pending.FastStraightSolution
import Hilbert16.MixedLayers.Weighted.Pending.FastTransferUnique
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. The straight continuation `mixedFast_straight_solution` and the polygon continuation
`mixedFast_polygon_solution` agree on the overlap of their clocks (`mixedFast_overlap_agree`: at real points both are the
real-time solution), so the output is the straight endpoint on straight clocks and the polygon value elsewhere; real admitted
clocks are straight, where `mixedFast_transfer_eq_of_solution` identifies the actual transfer. -/
/-- The continued fast-damping passage exists. Source: `08-mixed.tex:261–305`. -/
theorem exists_mixedFastPassage (h : S.damped = true) : Nonempty (MixedFastPassage S) := by
  classical
  obtain ⟨K₀, hK₀, hpoly⟩ := mixedFast_polygon_solution h
  have hKK : K₀ ≤ 2 * K₀ / 2 := by linarith
  obtain ⟨T₀, hT₀, hpolyT⟩ := hpoly (2 * K₀ / 2) hKK
  have hTl : 64 * (2 * K₀) + 68 ≤ max (2 * T₀) (64 * (2 * K₀) + 68) := le_max_right _ _
  have hT0 : T₀ ≤ max (2 * T₀) (64 * (2 * K₀) + 68) / 2 := by
    have := le_max_left (2 * T₀) (64 * (2 * K₀) + 68); linarith
  have hTpos : 0 < max (2 * T₀) (64 * (2 * K₀) + 68) / 2 := by linarith
  obtain ⟨v, hva, hvb, hvr⟩ := hpolyT _ hT0
  obtain ⟨u, hua, -, hus, -⟩ := mixedFast_straight_solution h hTpos
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hopen := isOpen_mixedFastClockParts hTpos (2 * K₀ / 2) 17
  have hbox : IsOpen (mixedFastOuterBox S) := isOpen_mixedCoefficientBox S _ _ _
  have hagree := mixedFast_overlap_agree hTpos (by linarith) (by norm_num) (hua 1 h1) hva (fun q hq hr => by
    obtain ⟨hq0, hqs⟩ := hus q ⟨hq.1.1, hq.2⟩
    exact (hvr q ⟨hq.1.2, hq.2⟩ hr (u q) hq0 hqs).symm)
  let out : ℂ × ℂ → MixedCoefficientPoint S → ℂ := fun p x =>
    if p ∈ mixedFastStraightClocks (max (2 * T₀) (64 * (2 * K₀) + 68) / 2) 17 then u (p, x) 1 else v (p, x)
  have hout_s : ∀ p x, p ∈ mixedFastStraightClocks (max (2 * T₀) (64 * (2 * K₀) + 68) / 2) 17 →
      out p x = u (p, x) 1 := fun p x hp => if_pos hp
  have hout_p : ∀ p x, p ∈ mixedFastPolygonClocks (max (2 * T₀) (64 * (2 * K₀) + 68) / 2) (2 * K₀ / 2) 17 →
      x ∈ mixedFastOuterBox S → out p x = v (p, x) := by
    intro p x hp hx
    by_cases hs : p ∈ mixedFastStraightClocks (max (2 * T₀) (64 * (2 * K₀) + 68) / 2) 17
    · rw [hout_s p x hs]; exact hagree (p, x) ⟨⟨hs, hp⟩, hx⟩
    · exact if_neg hs
  refine ⟨{
    output := out
    threshold := max (2 * T₀) (64 * (2 * K₀) + 68)
    offset := 2 * K₀
    offset_large := by linarith
    threshold_large := hTl
    analytic := ?_
    outputBound := S.stateRadius / 2
    output_bounded := ?_
    real_identity := ?_
    straight_solution := ?_ }⟩
  · rintro ⟨p, x⟩ ⟨hp | hp, hx⟩
    · refine (hua 1 h1 (p, x) ⟨hp, hx⟩).congr ?_
      filter_upwards [(hopen.1.prod hbox).mem_nhds ⟨hp, hx⟩] with q hq
      exact (hout_s q.1 q.2 hq.1).symm
    · refine (hva (p, x) ⟨hp, hx⟩).congr ?_
      filter_upwards [(hopen.2.prod hbox).mem_nhds ⟨hp, hx⟩] with q hq
      exact (hout_p q.1 q.2 hq.1 hq.2).symm
  · rintro p (hp | hp) x hx
    · rw [hout_s p x hp]; exact ((hus (p, x) ⟨hp, hx⟩).2 1 h1).1.le
    · rw [hout_p p x hp hx]; exact (hvb (p, x) ⟨hp, hx⟩).le
  · intro a Kk Ck x hx
    show (((Ck.layout x).1 : ℂ), ((Ck.layout x).2.1 : ℂ)) ∈ _ → mixedKernelPoint Ck x ∈ mixedFastOuterBox S →
      (Kk.transfer x : ℂ) = out (((Ck.layout x).1 : ℂ), ((Ck.layout x).2.1 : ℂ)) (mixedKernelPoint Ck x)
    intro hcl hkb
    have hstr : (((Ck.layout x).1 : ℂ), ((Ck.layout x).2.1 : ℂ)) ∈
        mixedFastStraightClocks (max (2 * T₀) (64 * (2 * K₀) + 68) / 2) 17 := by
      rcases hcl with hs | hp
      · exact hs
      · obtain ⟨hL, hW, -⟩ := hp
        refine ⟨hL, ?_, hW⟩
        simp only [Complex.ofReal_re] at hL ⊢
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
    rw [hout_s _ _ hstr]
    obtain ⟨h0, hsol⟩ := hus (_, mixedKernelPoint Ck x) ⟨hstr, hkb⟩
    exact mixedFast_transfer_eq_of_solution h Ck x hx _ h0 hsol
  · intro p hp x hx
    obtain ⟨h0, hsol⟩ := hus (p, x) ⟨hp, hx⟩
    exact ⟨u (p, x), h0, (hout_s p x hp).symm, hsol⟩

end Hilbert16.MixedLayers
