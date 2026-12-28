import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Metric Set in
private theorem frameContextSourceDomains_dichotomy
    (C : PacketCore Tag F n b) {K L : PacketRequest m n k b} {O : PacketRequest m n k b}
    {V : Set (ComplexSpace n)}
    (hV : V ∈ frameContextSourceDomains C L) :
    V ∈ frameContextSourceDomains C K ∨
      PacketRequest.NewItemDomain (frameContextCutCore C) (K.overlay O) L
        (Metric.ball (fun j => (b j : ℂ)) (cutRadius b V)) := by
  unfold frameContextSourceDomains at hV ⊢
  rcases List.mem_append.mp hV with hV | hV
  · rcases List.mem_append.mp hV with hV | hV
    · obtain ⟨t, htL, hVt⟩ := List.mem_flatMap.mp hV
      by_cases htK : t ∈ K.transitions
      · left
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, htK, hVt⟩))
      · right
        refine Or.inl ⟨t, htL, htK, ?_⟩
        unfold frameContextCutCore
        dsimp
        exact List.mem_append_right _ (List.mem_map.mpr ⟨V, hVt, rfl⟩)
    · obtain ⟨x, hxL, hVx⟩ := List.mem_flatMap.mp hV
      rw [Finset.mem_toList] at hxL
      by_cases hxK : x ∈ K.labels
      · left
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hxK, hVx⟩
      · right
        refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
        unfold frameContextCutCore
        dsimp
        exact List.mem_append_right _ (List.mem_map.mpr ⟨V, hVx, rfl⟩)
  · obtain ⟨u, huL, hVu⟩ := List.mem_flatMap.mp hV
    by_cases huK : u ∈ K.domainUses
    · left
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, huK, hVu⟩)
    · right
      refine Or.inr (Or.inr ⟨u, huL, huK, ?_⟩)
      unfold frameContextCutCore
      dsimp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨V, hVu, rfl⟩)

open Metric Set in
private theorem dist_lt_cutRadius_of_mem_sourceDomains
    (C : PacketCore Tag F n b) {K L O : PacketRequest m n k b}
    (hfit : OrdinaryRoomFits (frameContextCutCore C) (K.overlay O) L)
    {z : ComplexSpace n} (hz_large : z ∈ closure O.ordinary.larger)
    {c : ℝ} (hc : 0 < c) (hc1 : 1 ≤ c)
    (hzK : dist z (fun j => (b j : ℂ)) < c * frameContextSourceRadius C K)
    {V : Set (ComplexSpace n)} (hV : V ∈ frameContextSourceDomains C L) :
    dist z (fun j => (b j : ℂ)) < c * cutRadius b V := by
  rcases frameContextSourceDomains_dichotomy C hV (O := O) with hV_old | hNew
  · have hle : frameContextSourceRadius C K ≤ cutRadius b V :=
      listCutRadius_le hV_old
    calc dist z (fun j => (b j : ℂ)) < c * frameContextSourceRadius C K := hzK
      _ ≤ c * cutRadius b V := mul_le_mul_of_nonneg_left hle hc.le
  · have h_subset : closure (K.overlay O).ordinary.larger ⊆
        Metric.ball (fun j => (b j : ℂ)) (cutRadius b V) :=
      hfit.2.2 _ hNew
    have hz_ball : z ∈ Metric.ball (fun j => (b j : ℂ)) (cutRadius b V) :=
      h_subset hz_large
    have hz_dist : dist z (fun j => (b j : ℂ)) < cutRadius b V :=
      Metric.mem_ball.mp hz_ball
    have h_pos : 0 < cutRadius b V := cutRadius_pos b V
    calc dist z (fun j => (b j : ℂ)) < cutRadius b V := hz_dist
      _ = 1 * cutRadius b V := (one_mul _).symm
      _ ≤ c * cutRadius b V := mul_le_mul_of_nonneg_right hc1 h_pos.le

open Metric Set in
private theorem dist_lt_frameContextSourceRadius
    (C : PacketCore Tag F n b) {K L O : PacketRequest m n k b}
    (hfit : OrdinaryRoomFits (frameContextCutCore C) (K.overlay O) L)
    {z : ComplexSpace n} (hz_large : z ∈ closure O.ordinary.larger)
    {c : ℝ} (hc : 0 < c) (hc1 : 1 ≤ c)
    (hzK : dist z (fun j => (b j : ℂ)) < c * frameContextSourceRadius C K) :
    dist z (fun j => (b j : ℂ)) < c * frameContextSourceRadius C L := by
  have ha : dist z (fun j => (b j : ℂ)) < c := by
    have hle := listCutRadius_le_one b (frameContextSourceDomains C K)
    calc dist z (fun j => (b j : ℂ)) < c * frameContextSourceRadius C K := hzK
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hle hc.le
      _ = c := mul_one c
  unfold frameContextSourceRadius listCutRadius
  refine lt_mul_minRadius hc ha ?_
  intro r hr
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hr
  exact dist_lt_cutRadius_of_mem_sourceDomains C hfit hz_large hc hc1 hzK hV

/- The old refinement puts O in both old cut balls. For a domain entry
of L, either it occurs in K and the old radius pays it, or its generating
item is new: hfit pays its appended fixed guard in frameContextCutCore C.
Apply lt_mul_minRadius with factors one and two, then both input subrooms.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- A later fit on the explicit guarded core retains both prescribed boxes
inside the concrete new source cut. No arbitrary fallback is identified. -/
theorem frameContextSourceRequest_keepsIn (C : PacketCore Tag F n b)
    (K L O : PacketRequest m n k b)
    (hold : (frameContextSourceRequest C K).Refines O)
    (hfit : OrdinaryRoomFits (frameContextCutCore C) (K.overlay O) L)
    (hsmall : O.ordinary.smaller ⊆ L.ordinary.smaller)
    (hlarge : O.ordinary.larger ⊆ L.ordinary.larger) :
    O.ordinary.smaller ⊆ (frameContextSourceRequest C L).ordinary.smaller ∧
      O.ordinary.larger ⊆ (frameContextSourceRequest C L).ordinary.larger := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOSmall, hOLarge, _⟩ := hold
  constructor
  · intro z hz
    refine ⟨hsmall hz, ?_⟩
    have hzK_dist : dist z (fun j => (b j : ℂ)) < 1 * frameContextSourceRadius C K := by
      rw [one_mul]
      exact Metric.mem_ball.mp (hOSmall hz).2
    have hz_large : z ∈ closure O.ordinary.larger :=
      subset_closure (O.ordinary.closure_inside (subset_closure hz))
    have hzL_dist := dist_lt_frameContextSourceRadius C hfit hz_large one_pos le_rfl hzK_dist
    rw [one_mul] at hzL_dist
    exact Metric.mem_ball.mpr hzL_dist
  · intro z hz
    refine ⟨hlarge hz, ?_⟩
    have hc : (0 : ℝ) < 2 := by norm_num
    have hc1 : (1 : ℝ) ≤ 2 := by norm_num
    have hzK_dist : dist z (fun j => (b j : ℂ)) < 2 * frameContextSourceRadius C K :=
      Metric.mem_ball.mp (hOLarge hz).2
    have hz_large : z ∈ closure O.ordinary.larger := subset_closure hz
    have hzL_dist := dist_lt_frameContextSourceRadius C hfit hz_large hc hc1 hzK_dist
    exact Metric.mem_ball.mpr hzL_dist

end Hilbert16.FramePolynomial
