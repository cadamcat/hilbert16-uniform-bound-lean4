import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.RealPoint
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastClockPartsOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonConfig
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonFrozen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonOKOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonPathIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonReal
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proof structure. Admissible offsets exist at every far polygon clock pair (`mixedFast_polygon_config`); the frozen polygon
solution is holomorphic in the clocks, the coefficient point and the offsets (`mixedFast_polygon_frozen`); its endpoint does not
depend on the admissible offsets (`mixedFast_polygon_endpoint_eq`), so choosing offsets pointwise gives a function that locally
agrees with a frozen one; at real clocks the chosen offsets are real and the endpoint is the real-time endpoint
(`mixedFast_polygon_real`). -/
/-- The continued passage along the polygon: holomorphic on the polygon clocks and the outer box, in half the state disk,
and at real points the endpoint of every real-time solution in half the state disk. Source: `08-mixed.tex:261–303`. -/
theorem mixedFast_polygon_solution {S : MixedSpec} (h : S.damped = true) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ v : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ,
        AnalyticOnNhd ℂ v (mixedFastPolygonClocks T K 17 ×ˢ mixedFastOuterBox S) ∧
        (∀ q ∈ mixedFastPolygonClocks T K 17 ×ˢ mixedFastOuterBox S, ‖v q‖ < S.stateRadius / 2) ∧
        ∀ q ∈ mixedFastPolygonClocks T K 17 ×ˢ mixedFastOuterBox S, mixedFastRealPoint q →
          ∀ z : ℝ → ℂ, z 0 = q.2.2.2.1 →
            (∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius / 2 ∧
              HasDerivWithinAt z (mixedFastField S q.1.1 q.1.2 t (z t) q.2) (Icc 0 1) t) →
            v q = z 1 := by
  classical
  obtain ⟨K₀, hK₀, hcfg⟩ := mixedFast_polygon_config h
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨T₀, hT₀, hcfgT⟩ := hcfg K hK
  refine ⟨T₀, hT₀, fun T hT => ?_⟩
  obtain ⟨E, hEa, hEs⟩ := mixedFast_polygon_frozen h
  have hc := hcfgT T hT
  let σf : ℂ × ℂ → ℂ × ℂ := fun p =>
    if hp : p ∈ mixedFastPolygonClocks T K 17 then (hc p hp).choose else 0
  have hσf : ∀ p (hp : p ∈ mixedFastPolygonClocks T K 17), MixedFastPolygonOK S p.1 p.2 (σf p) ∧
      (p.1.im = 0 → p.2.im = 0 → (σf p).1.im = 0 ∧ (σf p).2.im = 0) := by
    intro p hp
    simp only [σf, dif_pos hp]
    exact (hc p hp).choose_spec
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  have hOK := isOpen_mixedFastPolygonOK S
  have hbox : IsOpen (mixedFastOuterBox S) := isOpen_mixedCoefficientBox S _ _ _
  have hpoly : IsOpen (mixedFastPolygonClocks T K 17) := (isOpen_mixedFastClockParts hTpos K 17).2
  refine ⟨fun q => E (q, σf q.1), ?_, ?_, ?_⟩
  · rintro q ⟨hq1, hq2⟩
    have hq0 : MixedFastPolygonOK S q.1.1 q.1.2 (σf q.1) := (hσf q.1 hq1).1
    have hmap : Continuous (fun r : (ℂ × ℂ) × MixedCoefficientPoint S => (r.1, σf q.1)) :=
      continuous_fst.prodMk continuous_const
    have hNopen : IsOpen ((fun r : (ℂ × ℂ) × MixedCoefficientPoint S => (r.1, σf q.1)) ⁻¹'
        {u : (ℂ × ℂ) × (ℂ × ℂ) | MixedFastPolygonOK S u.1.1 u.1.2 u.2} ∩
        (Prod.snd ⁻¹' mixedFastOuterBox S) ∩ (Prod.fst ⁻¹' mixedFastPolygonClocks T K 17)) :=
      ((hOK.preimage hmap).inter (hbox.preimage continuous_snd)).inter (hpoly.preimage continuous_fst)
    have hEq : AnalyticAt ℂ (fun r : (ℂ × ℂ) × MixedCoefficientPoint S => E (r, σf q.1)) q := by
      have h1 : AnalyticAt ℂ (fun r : (ℂ × ℂ) × MixedCoefficientPoint S => (r, σf q.1)) q :=
        analyticAt_id.prod analyticAt_const
      exact AnalyticAt.comp (f := fun r : (ℂ × ℂ) × MixedCoefficientPoint S => (r, σf q.1)) (x := q)
        (hEa (q, σf q.1) ⟨hq0, hq2⟩) h1
    refine hEq.congr ?_
    filter_upwards [hNopen.mem_nhds ⟨⟨hq0, hq2⟩, hq1⟩] with r hr
    obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hr
    have hOKr : MixedFastPolygonOK S r.1.1 r.1.2 (σf r.1) := (hσf r.1 hr3).1
    obtain ⟨z, hz, hzE⟩ := hEs (r, σf q.1) hr1 hr2
    obtain ⟨z', hz', hzE'⟩ := hEs (r, σf r.1) hOKr hr2
    show E (r, σf q.1) = E (r, σf r.1)
    rw [← hzE, ← hzE']
    exact mixedFast_polygon_endpoint_eq h hr2 hr1 hOKr hz hz'
  · rintro q ⟨hq1, hq2⟩
    obtain ⟨z, hz, hzE⟩ := hEs (q, σf q.1) (hσf q.1 hq1).1 hq2
    show ‖E (q, σf q.1)‖ < S.stateRadius / 2
    rw [← hzE]
    exact (hz.2.2.2 2 1 ⟨zero_le_one, le_rfl⟩).1
  · rintro q ⟨hq1, hq2⟩ hr z hz0 hz
    have hσr := (hσf q.1 hq1).2 hr.1 hr.2.1
    obtain ⟨zp, hzp, hzE⟩ := hEs (q, σf q.1) (hσf q.1 hq1).1 hq2
    show E (q, σf q.1) = z 1
    rw [← hzE]
    exact mixedFast_polygon_real h hr.1 hr.2.1 hq2 hσr (hσf q.1 hq1).1 hzp z hz0 hz

end Hilbert16.MixedLayers
