import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-!
# Coverage of the layer raw jet from its three room conditions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem complexOrdinaryPart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem last_ne_zero {m : ℕ} (hm : 0 < m) : Fin.last m ≠ 0 := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at hval
  omega

private theorem layerBoundedBox_mono {a i p a' i' p' : ℝ} (ha : a ≤ a') (hi : i ≤ i') (hp : p ≤ p')
    {w : LayerBoundedPoint S} (hw : w ∈ layerBoundedBox S a i p) : w ∈ layerBoundedBox S a' i' p' :=
  ⟨hw.1.trans_le ha, hw.2.1.trans_le ha, hw.2.2.1.trans_le hi, hw.2.2.2.trans_le hp⟩

/- Proof sketch. Given `R M p ε`, take `Hs, Hp` from `hsector R M p ε`, `hpres R M p ε` and
`H := ⟨Hs.comparisons ++ Hp.comparisons⟩` (comparisons: `List.mem_append`; `H.Ready` gives both
readinesses). Note `complexOrdinaryPart (T.input z) = T.ordinary.value z` (`PacketTest.input`,
`Fin.append_left`). Labels `⟨j.castSucc, α⟩`: unfold `layerRawJet`, `layerRaw`. If `j.castSucc = 0`
(so `j = 0 ≤ layerLeadNode A`) or the prefix label is not absent and `j.val ≤ (layerLeadNode A).val`
(`layerPrefixRaw`, first branch): the raw function is `layerCentral` (`holomorphicLiftedFunction`:
`Representative = FlagLift F`, `tag = id`, constant domain `layerCentralDomain Φ Y`); take
`r := flagBandLift T.path j`; membership: ordinary part in `Y.ordinaryDomain` and the bounded point in
the box (from `hord`, `layerBoxRoom`; the library box lies in the doubled box), clock in the sector from
`hsector` (`LayerChartData.point` is the pair of `flagComplexClock` and `layerBoundedPointAt`). Absent
labels: `zeroLifted`, domain `univ`, tag `id`. `j.castSucc ≠ Fin.last m`. Otherwise (`(layerLeadNode A).val <
j.val`): the second branch of `layerPrefixRaw` (tag `id`, domain `layerPrefixDomain`): `hpres` and the box
from `hord`. Domain uses with last labels: `Fin.last m ≠ 0` (`m > 0`); absent ⇒ `univ`; otherwise
`ordinaryCoefficientLift`, whose domain is the ordinary preimage of the coefficient domain, which is one
of the sets whose components are intersected in the domain-use factor of `leafComponentRoom` (`.1`, `Set.mem_iInter₂`, `dif_pos`,
`connectedComponentIn_subset`, `Set.inter_subset_left`), given by `hord`. -/
/-- The layer raw jet covers the far rooms of every chart-room test of a plan whose rooms lie
in the layer box room and the terminal coefficient domains, once the clock is in the passage
sector on the bands up to the leading node and the presentation point is in the presentation
room on the later bands. -/
theorem layerRawJet_coverage (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : LayerChartData A E) (hsm : LayerPrefixSmooth X C word Y)
    (plan : ∀ R' : PacketRequest m n k b,
      PlannedPacketRequest ((layerRawJet X C hC A word E Y hsm).toCore (layerMap_nodes_pos A)) R')
    (hord : ∀ (R' : PacketRequest m n k b) (T : PacketTest F n b (plan R').working) sign
      (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ layerBoxRoom B Y ∩
          leafComponentRoom (layerRawJet X C hC A word E Y hsm).toPacketAtlas (plan R').working
            (layerBoxRoom B Y))
    (hsector : ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan R').working, ChartTestRooms E T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign (j : Fin m) z, j.val ≤ (layerLeadNode A).val →
            z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) ∈
              clockSector Φ.sectorThreshold Φ.sectorSlope)
    (hpres : ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan R').working, ChartTestRooms E T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign (j : Fin m) z, (layerLeadNode A).val < j.val →
            z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            T.input z ∈ (layerPresentation X C word Y 0 0).extractDomain j.val) :
    ChartCoverage (layerRawJet X C hC A word E Y hsm) (layerMap_nodes_pos A) plan := by
  intro R M p ε
  obtain ⟨Hs, hHsc, hHs⟩ := hsector R M p ε
  obtain ⟨Hp, hHpc, hHp⟩ := hpres R M p ε
  let H : RateThreshold m := ⟨Hs.comparisons ++ Hp.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hHsc e h
    · exact hHpc e h
  · intro T hTR hM hbp hpp hε
    have hReady_s : ∀ {u : ℝ}, H.Ready T.path u → Hs.Ready T.path u :=
      fun {u} hR e he => hR e (List.mem_append_left _ he)
    have hReady_p : ∀ {u : ℝ}, H.Ready T.path u → Hp.Ready T.path u :=
      fun {u} hR e he => hR e (List.mem_append_right _ he)
    let jet := layerRawJet X C hC A word E Y hsm
    have readPrefix (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
        (hz : z ∈ (T.geometry.room sign j).domain) (hR : H.Ready T.path z.re) :
        ∃ r, (jet.raw sign ⟨j.castSucc, α⟩).tag r = flagBandLift T.path j ∧
          T.input z ∈ (jet.raw sign ⟨j.castSucc, α⟩).domain r := by
      unfold jet
      have hop := complexOrdinaryPart_input T z
      have hord_box := (hord R T sign j z hz).1
      have hord_ord : T.ordinary.value z ∈ Y.ordinaryDomain := hord_box.1
      have hord_bp : layerBoundedPointAt Y (T.ordinary.value z) ∈
          layerBoundedBox S (B.amplitude - layerBoxMargin B A)
            (B.inputRadius - layerBoxMargin B A) (B.parameterRadius - layerBoxMargin B A) := hord_box.2
      have hmargin : 0 ≤ layerBoxMargin B A := le_max_left 0 _
      have hbp_single : layerBoundedPointAt Y (T.ordinary.value z) ∈
          layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius :=
        layerBoundedBox_mono (sub_le_self _ hmargin) (sub_le_self _ hmargin)
          (sub_le_self _ hmargin) hord_bp
      have hbp_double : layerBoundedPointAt Y (T.ordinary.value z) ∈
          layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
        layerBoundedBox_mono
          ((sub_le_self _ hmargin).trans (by linarith [B.amplitude_positive]))
          ((sub_le_self _ hmargin).trans (by linarith [B.input_positive]))
          ((sub_le_self _ hmargin).trans (by linarith [B.parameter_positive]))
          hord_bp
      have hj_ne_last : (j.castSucc : Fin (m + 1)) ≠ Fin.last m :=
        ne_of_lt (Fin.castSucc_lt_last j)
      have hraw : (layerRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
          layerRaw Φ Y word (layerTree X C A word) (layerPrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ := rfl
      rw [hraw]
      unfold layerRaw
      by_cases hj0 : (j.castSucc : Fin (m + 1)) = 0
      · have hj0' : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := hj0
        rw [if_pos hj0']
        refine ⟨flagBandLift T.path j, rfl, ?_⟩
        have hjval0 : j.val = 0 := by
          have := congr_arg Fin.val hj0
          exact this
        have hjle : j.val ≤ (layerLeadNode A).val := by
          rw [hjval0]
          exact Nat.zero_le _
        refine ⟨by rw [hop]; exact hord_ord, ?_⟩
        refine ⟨hHs T hTR hM hbp hpp hε sign j z hjle hz (hReady_s hR), ?_⟩
        change (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart (T.input z)))).2 ∈ _
        change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈ _
        rw [hop]
        exact hbp_double
      · have hj0' : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hj0
        rw [if_neg hj0']
        by_cases habs : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩
        · rw [if_pos habs]
          exact ⟨flagBandLift T.path j, rfl, trivial⟩
        · rw [if_neg habs]
          have hj_ne_last' : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := hj_ne_last
          rw [dif_neg hj_ne_last']
          by_cases hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val
          · have heq : layerPrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ = layerCentral Φ Y word := by
              unfold layerPrefixRaw
              exact dif_pos hle
            rw [heq]
            refine ⟨flagBandLift T.path j, rfl, ?_⟩
            have hle' : j.val ≤ (layerLeadNode A).val := hle
            refine ⟨by rw [hop]; exact hord_ord, ?_⟩
            refine ⟨hHs T hTR hM hbp hpp hε sign j z hle' hz (hReady_s hR), ?_⟩
            change (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart (T.input z)))).2 ∈ _
            change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈ _
            rw [hop]
            exact hbp_double
          · have heq : layerPrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ =
                { Representative := FlagLift F
                  tag := id
                  domain := fun _ => layerPrefixDomain X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                  domain_open := fun _ => isOpen_layerPrefixDomain X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                  value := fun _ => layerPrefixValue X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                    (Nat.lt_succ_iff.mp (⟨j.castSucc, α⟩ : PacketLabel m).1.isLt) (⟨j.castSucc, α⟩ : PacketLabel m).2
                  smooth := fun _ => (hsm (⟨j.castSucc, α⟩ : PacketLabel m).1.val _ (⟨j.castSucc, α⟩ : PacketLabel m).2 (by omega)).of_le le_top
                  overlap := fun _ _ _ _ _ => rfl } := by
              unfold layerPrefixRaw
              exact dif_neg hle
            rw [heq]
            refine ⟨flagBandLift T.path j, rfl, ?_⟩
            dsimp only
            have hlt : (layerLeadNode A).val < j.val := not_le.mp hle
            refine ⟨hHp T hTR hM hbp hpp hε sign j z hlt hz (hReady_p hR), ?_⟩
            change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈
              layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius
            rw [hop]
            exact hbp_single
    have terminal (u : PacketDomainUse m) (hu : u ∈ (plan R).working.domainUses)
        (hlast : u.label.1 = Fin.last m) (z : ℂ)
        (hz : z ∈ (T.geometry.room u.sign u.owner).domain) :
        ∃ r, (jet.raw u.sign u.label).tag r = some T.path ∧
          T.input z ∈ (jet.raw u.sign u.label).domain r := by
      unfold jet
      have hop := complexOrdinaryPart_input T z
      have hcomp := (hord R T u.sign u.owner z hz).2
      have hmem := Set.mem_iInter₂.mp hcomp.1 u hu
      rw [dif_pos hlast] at hmem
      have hsub := connectedComponentIn_subset _ _ hmem
      have hcoeff_mem := hsub.1
      have hlast_ne_0 : (u.label.1 : Fin (m + 1)) ≠ 0 := by
        rw [hlast]
        exact last_ne_zero (layerMap_nodes_pos A)
      have hraw : (layerRawJet X C hC A word E Y hsm).raw u.sign u.label =
          layerRaw Φ Y word (layerTree X C A word) (layerPrefixRaw X C hC A word E Y hsm) u.sign u.label := rfl
      rw [hraw]
      unfold layerRaw
      rw [if_neg hlast_ne_0]
      by_cases habs : labelAbsent (layerTree X C A word) u.sign u.label
      · rw [if_pos habs]
        exact ⟨some T.path, rfl, trivial⟩
      · rw [if_neg habs]
        rw [dif_pos hlast]
        refine ⟨some T.path, rfl, ?_⟩
        have heq : (ordinaryCoefficientLift (k := k) (flagCoefficient (((layerTree X C A word).array u.sign).coeff
            (exponentOfCoordinates m (leafExponent u.label hlast)))) (FlagLift F)).domain (some T.path) =
            {x | complexOrdinaryPart x ∈ (flagCoefficient (((layerTree X C A word).array u.sign).coeff
              (exponentOfCoordinates m (leafExponent u.label hlast)))).domain} := rfl
        rw [heq]
        change complexOrdinaryPart (T.input z) ∈
          ((layerRawJet X C hC A word E Y hsm).coefficient u.sign (leafExponent u.label hlast)).domain
        rw [hop]
        exact hcoeff_mem

    intro sign label z hwin hd
    have proper (s : Bool) (α : PacketLabel m) (j : Fin m) (he : j.castSucc = α.1)
        (hz : z ∈ (T.geometry.room s j).domain) :
        ∃ r, (jet.raw s α).tag r =
          (if h : α.1.val < m then flagBandLift T.path ⟨α.1.val, h⟩ else some T.path) ∧
          T.input z ∈ (jet.raw s α).domain r := by
      rcases α with ⟨d, v⟩
      change j.castSucc = d at he
      subst d
      simpa only [Fin.val_castSucc, dif_pos j.isLt] using readPrefix s j v z hz hwin.2
    rcases hd with ⟨j, v, rfl, _, hz⟩ | ⟨u, hu, _, rfl, rfl, ho, hz⟩
    · exact proper sign _ j rfl (T.ownerRegion_subset_domain _ _ _ hz)
    have room := T.ownerRegion_subset_domain _ _ _ hz
    by_cases hlast : u.label.1 = Fin.last m
    · have hnot : ¬u.label.1.val < m := by simp [hlast]
      rw [dif_neg hnot]
      exact terminal u hu hlast z room
    rcases ho with ho | ⟨hs, hf⟩ | ho
    · exact proper u.sign _ u.owner (Fin.ext ho) room
    · have hlt : u.owner.val + 1 < m := by
        have hne : u.label.1.val ≠ m := fun h => hlast (Fin.ext h)
        have := u.label.1.isLt
        omega
      rw [hf] at hz
      exact proper u.sign _ ⟨u.owner.val + 1, hlt⟩ (Fin.ext hs)
        (T.geometry.fringe_overlap _ _ hlt hz)
    · exact (hlast (Fin.ext ho)).elim

end Hilbert16.OneRateLayers
