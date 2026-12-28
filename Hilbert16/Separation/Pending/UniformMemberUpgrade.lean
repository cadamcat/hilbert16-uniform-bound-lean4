import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.ChildTransport
import Hilbert16.ZeroTargets.SelectedTest
import Hilbert16.ZeroTargets.TransportPackage
/-!
# One member's earlier-child upgrade from a family upgrade

A preceding-transition upgrade of the next family of a uniform child transition is read on member
`q`: on the member's outer raw determination, on the narrowing of the next family's member geometry
as the selected collar, and with a far threshold of the member coupling that places every point
beyond the narrowing's rooms and the upgrade's anchor margin. The upgrade's constant and precision
are the family upgrade's, the selected collar is the family narrowing at `q`, so the constants are
common to all members.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


/-- Heterogeneous tests over equal requests have equal same-packet paths. -/
private theorem samePacketPath_family_of_heq {R₀ R₁ R_fam : PacketRequest m n k b}
    {T : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁} {T_fam : PacketTest F n b R_fam}
    (hpath : SamePacketPath T T₁) (e₁ : R₁ = R_fam) (h₁ : HEq T₁ T_fam) :
    SamePacketPath T T_fam := by
  cases e₁
  obtain rfl := eq_of_heq h₁
  exact hpath

private theorem samePacketPath_of_heq_family {R₀ R₁ R_fam : PacketRequest m n k b}
    {T : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁} {T_fam : PacketTest F n b R_fam}
    (hpath : SamePacketPath T T_fam) (e₁ : R₁ = R_fam) (h₁ : HEq T₁ T_fam) :
    SamePacketPath T T₁ := by
  cases e₁
  obtain rfl := eq_of_heq h₁
  exact hpath

/-- Transport an angular narrowing along an HEq of tests. -/
private def transportNarrowing {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    (N : AngularNarrowing T₁.geometry j) : AngularNarrowing T₀.geometry j := by
  cases e
  obtain rfl := eq_of_heq h
  exact N

private theorem transportNarrowing_room {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} (sign : Bool) (i : Fin m) :
    (transportNarrowing e h N).geometry.room sign i = N.geometry.room sign i := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_epsilon {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.epsilon = N.geometry.epsilon := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_error {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.error = N.geometry.error := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_constant {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.constant = N.geometry.constant := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_sideWeight {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.sideWeight = N.geometry.sideWeight := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_polylogPower {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.polylogPower = N.geometry.polylogPower := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

private theorem transportNarrowing_bufferPower {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {j : Fin m}
    {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.bufferPower = N.geometry.bufferPower := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

/-- A point of the child narrowing's level-`p` fringe above its level-`p` collar is a
preceding-fringe target of the child coupling for member `q`. -/
private theorem familyNarrowingFringe_mem_precedingTargets {D : PacketData C}
    {p : Fin m} {ell : Space m} {c : ℝ} {hp : p.val + 1 < m}
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (q : ℕ) (sign : Bool) (z : ℂ)
    (hfr : z ∈ ((B.narrowing q).geometry.room sign p).fringe)
    (hgt : ((B.narrowing q).geometry.room sign p).good z.re +
      ((B.narrowing q).geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  let N := (B.narrowing q).geometry
  have hprev := ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)
  have hfrKeep : z ∈ (N.room sign p).fringe := hfr
  rcases hfr with ⟨hdom, hlow, hside⟩
  have hdom0 : z ∈ ((P'.source.family.test q).geometry.room sign p).domain :=
    (B.narrowing q).domains sign p hdom
  have hstart0 : ((P'.source.family.test q).geometry.room sign p).start < z.re := hdom0.1
  have hjoin := (B.narrowing q).inner_joins sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hrooms := (B.narrowing q).inner_rooms sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hlow0 : ((P'.source.family.test q).geometry.room sign p).good z.re -
      ((P'.source.family.test q).geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hlow
  have hfr0 : z ∈ ((P'.source.family.test q).geometry.room sign p).fringe := by
    refine ⟨hdom0, hlow0, ?_⟩
    rw [← hrooms.2]
    exact hside
  have hgt0 : ((P'.source.family.test q).geometry.room sign p).good z.re +
      ((P'.source.family.test q).geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hgt
  have hnextDom : z ∈ (N.room sign child).domain :=
    N.fringe_overlap sign p hp hfrKeep
  have hcommon : N.commonStart < z.re := by
    rw [← N.common_start sign p]
    exact hdom.1
  have hnest := N.contours_nested sign p hp z.re hcommon
  have hordered := (N.room sign child).ordered z.re hnextDom.1
  have hcollarPos := (N.room sign child).collar_positive z.re hnextDom.1
  have hwidthPos := (N.room sign child).side_positive z.re hnextDom.1
  have hparentWidthPos := (N.room sign p).side_positive z.re hdom.1
  have hnextSide : signedHeight sign z < (N.room sign child).side z.re := by
    rcases hordered with ⟨_, hordered, _⟩
    linarith
  have hcoupled : z ∈ coupledDomain N sign child := by
    change ∃ j : Fin m, j ≤ child ∧ z ∈ (N.room sign j).domain ∧
      (if j < child then signedHeight sign z <
        (N.room sign j).good z.re + (N.room sign j).collarWidth z.re
       else signedHeight sign z < (N.room sign child).side z.re)
    refine ⟨child, le_rfl, hnextDom, ?_⟩
    simpa using hnextSide
  change z ∈ coupledDomain N sign child ∧
    z ∈ ((P'.source.family.test q).geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).fringe ∧
    ((P'.source.family.test q).geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).good z.re +
      ((P'.source.family.test q).geometry.room sign (previousLevel child
        (Nat.succ_pos p.val))).collarWidth z.re < signedHeight sign z
  rw [hprev]
  exact ⟨hcoupled, hfr0, hgt0⟩

/-- The preceding fringe lies in the next family evaluation domain. -/
private theorem precedingFringe_mem_familyEvalDomain {D : PacketData C}
    {p : Fin m} {ell : Space m} {c : ℝ} {hp : p.val + 1 < m}
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (q : ℕ) (sign : Bool) (w : ℂ)
    (hfr : w ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val))
    (hw : (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold w.re) :
    w ∈ (P'.source.evaluation q).domain sign
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  have fr := hfr.2.1
  rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at fr
  have side := Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _
    ((B.narrowing q).coupled_subset sign hfr.1)
  exact (P'.coupling.coupled.packet q sign).piece_domain child le_rfl w
    ⟨⟨(P'.source.family.test q).geometry.fringe_overlap sign p hp fr, side.le⟩, hw⟩
    (fun h => absurd h (lt_irrefl _))

/-- A member upgrade records the depth of the next prefix family as its contour level.
Source: 03-separation.tex:901 to 907, 1065–1116, 1243–1256. -/
theorem uniform_member_upgrade_withContourLevel {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (q : ℕ) (far : CoupledFarThreshold (P.member q).coupled)
    (hstarts : ∀ u, (P.member q).test.path.start < u →
      far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing q).geometry.commonStart < u →
      far.threshold.Ready (P.member q).test.path u →
        (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ U : EarlierChildUpgrade (P.member q) c,
      U.constant = upgrade.constant ∧ U.precision = upgrade.precision ∧ U.far = far ∧
      U.contourHistory = P'.source.history q ∧
      U.selected.geometry.epsilon = (B.narrowing q).geometry.epsilon ∧
      U.selected.geometry.error = (B.narrowing q).geometry.error ∧
      U.selected.geometry.constant = (B.narrowing q).geometry.constant ∧
      U.selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      U.selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower ∧
      U.selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower ∧
      U.contourLevel = ⟨p.val + 1, hp⟩ := by
  have hI_next : SamePacketPath (P.member q).test (P'.member q).test := by
    have h := (I q).same_path
    rwa [hnext q] at h
  have hsame_fam : SamePacketPath (P.member q).test (P'.source.family.test q) :=
    samePacketPath_family_of_heq hI_next
      (P'.coupling.selection.request q) (P'.coupling.selection.tests q)
  have hcontour_path : SamePacketPath (P.member q).test
      ((D.pathSupply.state (P'.source.history q)).family.test ()) :=
    samePacketPath_of_heq_family hsame_fam
      (P'.source.request q) (P'.source.tests q)
  let N_selected := transportNarrowing (P'.source.request q) (P'.source.tests q) (B.narrowing q)
  let U : EarlierChildUpgrade (P.member q) c :=
    { zero := zero
      contourHistory := P'.source.history q
      contour_path := hcontour_path
      contour_order := by
        rw [P'.source.request q]
        exact P'.coupling.control.taylor_order (Nat.succ_pos p.val)
      contourLevel := ⟨p.val + 1, hp⟩
      contour_level := Nat.le_succ p.val
      selected := N_selected
      domain := fun sign => {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
        (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re}
      raw := fun sign =>
        { lift := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          jet := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).jet
          locally_represented := by
            intro z hz
            rw [child_label_next_prefix p ell c hp]
            have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
                (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re} →
                w ∈ (P'.source.evaluation q).domain sign
                  ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                    prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := fun w hw =>
              precedingFringe_mem_familyEvalDomain P' B q sign w hw.1 hw.2
            obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
              ((P'.source.evaluation q).raw sign
                ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                  prefixCoefficients (Function.update ell p c)
                    ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
            refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
            rw [ZeroTargets.samePacketPath_input_eq (P.member q).test (P'.source.family.test q) hsame_fam]
            exact h w ⟨hw.1, hdom w hw.2⟩ }
      lift := fun sign => by
        show ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          = (((P.member q).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).lift
        rw [child_label_next_prefix p ell c hp]
        have e1 := (P'.source.evaluation q).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e2 := ((P.member q).evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e_lift : (P'.source.evaluation q).lift sign ⟨p.val + 1, hp⟩
            = ((P.member q).evaluation ()).lift sign ⟨p.val + 1, hp⟩ := by
          have h_next : ((P'.member q).evaluation ()).lift = ((I q).next.evaluation ()).lift := by
            rw [(hnext q).symm]
          have h_all : (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift := by
            rw [← P'.coupling.selection.lifts q, h_next, (I q).lifts]
          rw [h_all]
        rw [e1, e_lift]
        exact e2.symm
      constant := upgrade.constant
      constant_positive := upgrade.constant_positive
      precision := upgrade.precision
      precision_positive := upgrade.precision_positive
      far := far
      selected_ready := fun u hu hfar sign j => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)]
        exact hstarts u ((P.member q).test.geometry.path_start.trans_lt hu) hfar sign j
      covers_fringe := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        exact ⟨familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt,
          ((sub_le_self _ P'.request.backstep_nonnegative).trans
            (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
          upgrade.far.packet_ready q z.re hupg⟩
      bound := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hmem := familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        have hb := upgrade.bound q sign (Nat.succ_pos p.val) z hmem hanchor hupg
        rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
        rw [← ZeroTargets.samePacketPath_joinCost_eq (P.member q).test (P'.source.family.test q) hsame_fam p z.re] at hb
        exact hb }
  refine ⟨U, rfl, rfl, rfl, rfl,
    transportNarrowing_epsilon _ _,
    transportNarrowing_error _ _,
    transportNarrowing_constant _ _,
    transportNarrowing_sideWeight _ _,
    transportNarrowing_polylogPower _ _,
    transportNarrowing_bufferPower _ _, rfl⟩

/-- A family upgrade of the next family gives member `q` an earlier-child upgrade with the family
upgrade's constant and precision and the family narrowing at `q` as the selected collar.
Source: 03-separation.tex:901 to 907, 1045–1058, 1065–1116, 1243–1256, 1336–1427. -/
theorem uniform_member_upgrade {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (q : ℕ) (far : CoupledFarThreshold (P.member q).coupled)
    (hstarts : ∀ u, (P.member q).test.path.start < u →
      far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing q).geometry.commonStart < u →
      far.threshold.Ready (P.member q).test.path u →
        (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ U : EarlierChildUpgrade (P.member q) c,
      U.constant = upgrade.constant ∧ U.precision = upgrade.precision ∧ U.far = far ∧
      U.contourHistory = P'.source.history q ∧
      U.selected.geometry.epsilon = (B.narrowing q).geometry.epsilon ∧
      U.selected.geometry.error = (B.narrowing q).geometry.error ∧
      U.selected.geometry.constant = (B.narrowing q).geometry.constant ∧
      U.selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      U.selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower ∧
      U.selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
  obtain ⟨U, hconstant, hprecision, hfar, hcontour, hepsilon, herror, hbound, hweight,
    hpolylog, hbuffer, _⟩ :=
    uniform_member_upgrade_withContourLevel P c hp below P' I hnext B upgrade zero q far hstarts hready
  exact ⟨U, hconstant, hprecision, hfar, hcontour, hepsilon, herror, hbound, hweight,
    hpolylog, hbuffer⟩

end Hilbert16.Separation
