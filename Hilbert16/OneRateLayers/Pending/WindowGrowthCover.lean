import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Source: `03-separation.tex:149–172; 08-mixed.tex:607–644`.

Apply hRegular to Q,U,V and combine their eventual statements with hP using hAnd. Keep the combined witnesses and map their conjunction pointwise. Growth/fringe fields are chosen by hcover. In a window choose the SINGLE column supplied by the P-window clause. The other three label classes are safe at EVERY column after the path start, so their safety holds at this same chosen column (the path start is at most the common start, which is before the window; readiness from the full-window premise). Construct RawSafeColumn by cases of hcover in both growth and entering fields. Never combine unrelated existential columns. The callbacks make this assembly independently auditable.
Constants: one common K/H on the SAME arbitrary-index family; simultaneous labels and full entering-collar persistence. -/
theorem eventualGrowth_of_windowCover {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (hRegular : ∀ Q : Bool → (j : Fin m) → Space j.val → Prop, RawRoomGrowthOn T E Q →
      EventuallyInThreshold T (fun K H => RawWindowBoundsOn T E Q K H ∧
        ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
          RawSafeColumnOn (E i) H K Q u))
    (hAnd : ∀ P Q : ℝ → RateThreshold m → Prop, EventuallyInThreshold T P →
      EventuallyInThreshold T Q → EventuallyInThreshold T (fun K H => P K H ∧ Q K H))
    (P Q U V : Bool → (j : Fin m) → Space j.val → Prop) (hP : RawWindowGrowthOn T E P)
    (hQ : RawRoomGrowthOn T E Q) (hU : RawRoomGrowthOn T E U) (hV : RawRoomGrowthOn T E V)
    (hcover : ∀ sign j α, P sign j α ∨ Q sign j α ∨ U sign j α ∨ V sign j α) :
    EventuallyInThreshold T (RawGrowthAt T E) := by
  have hQev : EventuallyInThreshold T (fun K H =>
      RawWindowBoundsOn T E Q K H ∧
        ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
          RawSafeColumnOn (E i) H K Q u) := hRegular Q hQ
  have hUev : EventuallyInThreshold T (fun K H =>
      RawWindowBoundsOn T E U K H ∧
        ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
          RawSafeColumnOn (E i) H K U u) := hRegular U hU
  have hVev : EventuallyInThreshold T (fun K H =>
      RawWindowBoundsOn T E V K H ∧
        ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
          RawSafeColumnOn (E i) H K V u) := hRegular V hV
  have hPQ := hAnd _ _ hP hQev
  have hPQU := hAnd _ _ hPQ hUev
  have hall := hAnd _ _ hPQU hVev
  obtain ⟨K₀, H₀, hH₀, hall⟩ := hall
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hK hH
  rcases hall K H hK hH with ⟨⟨⟨hPpair, hQpair⟩, hUpair⟩, hVpair⟩
  rcases hPpair with ⟨_hKnonneg, hPbounds⟩
  rcases hQpair with ⟨hQbounds, hQsafe⟩
  rcases hUpair with ⟨hUbounds, hUsafe⟩
  rcases hVpair with ⟨hVbounds, hVsafe⟩
  refine ⟨?_, ?_⟩
  · intro i sign j α hlabel word hw z hz admitted hready
    rcases hcover sign j α with hP' | hrest
    · exact hPbounds.growth i sign j α hlabel hP' word hw z hz admitted hready
    · rcases hrest with hQ' | hrest
      · exact hQbounds.growth i sign j α hlabel hQ' word hw z hz admitted hready
      · rcases hrest with hU' | hV'
        · exact hUbounds.growth i sign j α hlabel hU' word hw z hz admitted hready
        · exact hVbounds.growth i sign j α hlabel hV' word hw z hz admitted hready
  · refine ⟨?_, ?_⟩
    · intro i sign j α hlabel word hw z hz admitted hready
      rcases hcover sign j α with hP' | hrest
      · exact hPbounds.fringe i sign j α hlabel hP' word hw z hz admitted hready
      · rcases hrest with hQ' | hrest
        · exact hQbounds.fringe i sign j α hlabel hQ' word hw z hz admitted hready
        · rcases hrest with hU' | hV'
          · exact hUbounds.fringe i sign j α hlabel hU' word hw z hz admitted hready
          · exact hVbounds.fringe i sign j α hlabel hV' word hw z hz admitted hready
    · intro i a hstart hready
      obtain ⟨u, hu, hsafeP⟩ := hPbounds.windows i a hstart hready
      have hstartu : (T.test i).path.start < u :=
        lt_of_le_of_lt (T.test i).geometry.path_start (lt_of_lt_of_le hstart hu.1)
      have hreadyu : H.Ready (T.test i).path u := hready u hu
      have hsafeQ := hQsafe i u hstartu hreadyu
      have hsafeU := hUsafe i u hstartu hreadyu
      have hsafeV := hVsafe i u hstartu hreadyu
      have hsafe : RawSafeColumn (E i) H K u := by
        refine ⟨?_, ?_⟩
        · intro sign j α hlabel word hw z hz admitted hzu hzready
          rcases hcover sign j α with hP'' | hrest
          · exact hsafeP.growth sign j α hlabel hP'' word hw z hz admitted hzu hzready
          · rcases hrest with hQ' | hrest
            · exact hsafeQ.growth sign j α hlabel hQ' word hw z hz admitted hzu hzready
            · rcases hrest with hU' | hV'
              · exact hsafeU.growth sign j α hlabel hU' word hw z hz admitted hzu hzready
              · exact hsafeV.growth sign j α hlabel hV' word hw z hz admitted hzu hzready
        · intro sign j hj α hlabel henter word hw z hzprev hz admitted hzready hwindow
          rcases hcover sign j α with hP'' | hrest
          · exact hsafeP.entering sign j hj α hlabel hP'' henter word hw z hzprev hz admitted hzready hwindow
          · rcases hrest with hQ' | hrest
            · exact hsafeQ.entering sign j hj α hlabel hQ' henter word hw z hzprev hz admitted hzready hwindow
            · rcases hrest with hU' | hV'
              · exact hsafeU.entering sign j hj α hlabel hU' henter word hw z hzprev hz admitted hzready hwindow
              · exact hsafeV.entering sign j hj α hlabel hV' henter word hw z hzprev hz admitted hzready hwindow
      exact ⟨u, hu, hsafe⟩

end Hilbert16.OneRateLayers
