import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.UniformChildUpgradeOfMembers
import Hilbert16.Separation.Pending.UniformMemberTransportFar
import Hilbert16.Separation.Pending.UniformMemberUpgrade
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SelectedTest
/-!
# Transport of a family upgrade to every member, with common constants

A preceding-transition upgrade of the next family of a uniform child transition, read on each member's
outer raw determination and transported back to the member's parent path, gives every member an
earlier-child upgrade; the constants, the selected collars and the readiness come from the family
upgrade, hence are common.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Transport a shared path across the heterogeneous family test. -/
private theorem samePacketPath_family_of_heq {R₀ R₁ R_fam : PacketRequest m n k b}
    {T : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁} {T_fam : PacketTest F n b R_fam}
    (hpath : SamePacketPath T T₁) (e₁ : R₁ = R_fam) (h₁ : HEq T₁ T_fam) :
    SamePacketPath T T_fam := by
  cases e₁
  obtain rfl := eq_of_heq h₁
  exact hpath

/- The threshold separates finitely many early members, each with its own onset,
from a tail where the family uniform forward bounds apply. -/

private theorem mem_le_foldr_max_zero {l : List ℝ} {x : ℝ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

/- The shared onset needed before member transport. This construction stays over
the parent family's expressions and uses its anchor clock for the common bound. -/
private theorem exists_uniform_upgrade_far_local {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (hsame : ∀ q, SamePacketPath (P.member q).test (P'.source.family.test q))
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hnarrow : ∃ K T : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ max ((P'.source.family.test q).workingAnchor + K) T)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B) :
    ∃ (far : RateThreshold m) (X : ℕ → ℝ), familyGate P.source.family far ∧
      (∀ q, (B.narrowing q).geometry.commonStart ≤ X q) ∧
      (∀ q, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X q) ∧
      (∀ q u, X q ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) ∧
      ∀ q u, far.Ready (P.source.family.test q).path u →
        (P.member q).test.path.start < u ∧ X q + 1 ≤ u ∧
          (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
  classical
  obtain ⟨Kn, Tn, hKn⟩ := hnarrow
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (P'.source.anchors_far.eventually (eventually_ge_atTop (Tn - Kn)))
  obtain ⟨M', hM'⟩ := P'.anchor_offset

  let Hfree : RateThreshold m :=
    ⟨upgrade.far.threshold.comparisons.filter fun e => e.1.ClockFree⟩
  have hHfreeClock : Hfree.ClockFree := by
    intro e he
    rcases List.mem_filter.mp he with ⟨_, hclock⟩
    exact of_decide_eq_true hclock
  have hHfreeGate : familyGate P'.source.family Hfree := by
    intro e he
    rcases List.mem_filter.mp he with ⟨he, _⟩
    exact upgrade.far.expressions e he
  obtain ⟨N₁, hN₁⟩ := P'.source.forward Hfree hHfreeClock hHfreeGate
    (P'.request.backstep + 1) le_rfl
  set N := max N₁ N₂ with hNdef
  have hN : ∀ q, N ≤ q → ∀ u, (P'.source.family.test q).workingAnchor - (P'.request.backstep + 1) ≤ u →
      Hfree.Ready (P'.source.family.test q).path u :=
    fun q hq => hN₁ q (le_trans (le_max_left _ _) hq)

  have hsingle (q : ℕ) : ∃ T : ℝ, ∀ u : ℝ, T ≤ u →
      upgrade.far.threshold.Ready (P'.source.family.test q).path u := by
    have hready : ∀ᶠ u : ℝ in atTop,
        upgrade.far.threshold.Ready (P'.source.family.test q).path u := by
      change ∀ᶠ u : ℝ in atTop,
        ∀ e ∈ upgrade.far.threshold.comparisons,
          e.2 ≤ e.1.eval (P'.source.family.test q).path u
      apply (eventually_all_finite
        (List.finite_toSet upgrade.far.threshold.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hexpr⟩ := upgrade.far.expressions e he
      have hb := (P'.source.family.comparisons_diverge q t ht).eventually
        (eventually_ge_atTop e.2)
      rwa [← hexpr] at hb
    exact Filter.eventually_atTop.1 hready
  choose T hT using hsingle

  let clockBound : ℝ :=
    (upgrade.far.threshold.comparisons.map fun e => e.2).foldr max 0
  have hclockBound (e : RateExpression m × ℝ)
      (he : e ∈ upgrade.far.threshold.comparisons) : e.2 ≤ clockBound := by
    apply mem_le_foldr_max_zero
    exact List.mem_map.mpr ⟨e, he, rfl⟩

  let Kready : ℝ := max 0 clockBound
  have hKreadyNonneg : 0 ≤ Kready := le_max_left _ _
  have hKready : clockBound ≤ Kready := le_max_right _ _
  have hclockMargin (u : ℝ) (q : ℕ)
      (hu : (P'.source.family.test q).workingAnchor + Kready ≤ u) :
      clockBound ≤ u - (P'.source.family.test q).path.anchor := by
    have hworking := (P'.source.family.test q).working_anchor_after_tuning
    linarith

  have hlate (q : ℕ) (hq : N ≤ q) (u : ℝ)
      (hu : (P'.source.family.test q).workingAnchor -
        (P'.request.backstep + 1) ≤ u)
      (huclock : (P'.source.family.test q).workingAnchor + Kready ≤ u) :
      upgrade.far.threshold.Ready (P'.source.family.test q).path u := by
    intro e he
    by_cases hfree : e.1.ClockFree
    · exact hN q hq u hu e (List.mem_filter.mpr ⟨he, decide_eq_true hfree⟩)
    · obtain ⟨t, ht, hexpr⟩ := upgrade.far.expressions e he
      rcases P'.source.clock_split t ht with htfree | htclock
      · have hef : e.1.ClockFree := by simpa [hexpr] using htfree
        exact (hfree hef).elim
      · have heclock : e.1 = RateExpression.sinceAnchor := hexpr.trans htclock
        have hbound := hclockBound e he
        rw [heclock]
        change e.2 ≤ u - (P'.source.family.test q).path.anchor
        have hmargin := hclockMargin u q huclock
        linarith

  let K0 : ℝ := max upgrade.anchorMargin (max Kn Kready)
  have hMarginK0 : upgrade.anchorMargin ≤ K0 := le_max_left _ _
  have hKnK0 : Kn ≤ K0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKreadyK0 : Kready ≤ K0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK0Nonneg : 0 ≤ K0 := le_trans hKreadyNonneg hKreadyK0

  let X : ℕ → ℝ := fun q =>
    if q < N then
      max ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin)
        (max (B.narrowing q).geometry.commonStart (T q))
    else (P'.source.family.test q).workingAnchor + K0
  have hXearly (q : ℕ) (hq : q < N) :
      X q = max ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin)
        (max (B.narrowing q).geometry.commonStart (T q)) := by
    simp [X, hq]
  have hXlate (q : ℕ) (hq : N ≤ q) :
      X q = (P'.source.family.test q).workingAnchor + K0 := by
    simp [X, Nat.not_lt.mpr hq]

  have hXnarrow (q : ℕ) : (B.narrowing q).geometry.commonStart ≤ X q := by
    by_cases hq : q < N
    · rw [hXearly q hq]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have hqN : N ≤ q := Nat.le_of_not_lt hq
      rw [hXlate q hqN]
      calc
        (B.narrowing q).geometry.commonStart ≤
            max ((P'.source.family.test q).workingAnchor + Kn) Tn := hKn q
        _ ≤ (P'.source.family.test q).workingAnchor + K0 := by
          have hfar := hN₂ q (le_trans (le_max_right _ _) hqN)
          exact max_le (by linarith [hKnK0]) (by linarith [hKnK0])
  have hXanchor (q : ℕ) :
      (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X q := by
    by_cases hq : q < N
    · rw [hXearly q hq]
      exact le_max_left _ _
    · have hqN : N ≤ q := Nat.le_of_not_lt hq
      rw [hXlate q hqN]
      linarith [hMarginK0]
  have hXready (q : ℕ) (u : ℝ) (hu : X q ≤ u) :
      upgrade.far.threshold.Ready (P'.source.family.test q).path u := by
    by_cases hq : q < N
    · rw [hXearly q hq] at hu
      have hTle : T q ≤ u :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
      exact hT q u hTle
    · have hqN : N ≤ q := Nat.le_of_not_lt hq
      rw [hXlate q hqN] at hu
      have hforward : (P'.source.family.test q).workingAnchor -
          (P'.request.backstep + 1) ≤ u := by
        linarith [hK0Nonneg, P'.request.backstep_nonnegative]
      have huclock : (P'.source.family.test q).workingAnchor + Kready ≤ u := by
        linarith [hKreadyK0]
      exact hlate q hqN u hforward huclock

  let earlyBound : ℝ := ∑ q ∈ Finset.range N,
    max 0 (X q + 1 - (P.source.family.test q).path.anchor)
  let c₀ : ℝ := max 1 (max (M' + K0 + 1) earlyBound)
  have hc₀One : 1 ≤ c₀ := le_max_left _ _
  have hc₀Late : M' + K0 + 1 ≤ c₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc₀Early : earlyBound ≤ c₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)

  have hparentPath (q : ℕ) :
      SamePacketPath (P.member q).test (P.source.family.test q) := by
    exact samePacketPath_family_of_heq ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (P.coupling.selection.request q) (P.coupling.selection.tests q)

  have hXbound (q : ℕ) :
      X q + 1 ≤ (P.source.family.test q).path.anchor + c₀ := by
    obtain ⟨_, _, _, _, hnextAnchor, _⟩ := hsame q
    obtain ⟨_, _, _, _, hparentAnchor, _⟩ := hparentPath q
    have hnextParent : (P'.source.family.test q).path.anchor =
        (P.source.family.test q).path.anchor := hnextAnchor.symm.trans hparentAnchor
    by_cases hq : q < N
    ·
      have hmem : q ∈ Finset.range N := Finset.mem_range.mpr hq
      have hterm : max 0 (X q + 1 - (P.source.family.test q).path.anchor) ≤ earlyBound := by
        dsimp [earlyBound]
        exact Finset.single_le_sum
          (f := fun r => max 0 (X r + 1 - (P.source.family.test r).path.anchor))
          (fun r _ => le_max_left 0 _) hmem
      have hdiff : X q + 1 - (P.source.family.test q).path.anchor ≤
          max 0 (X q + 1 - (P.source.family.test q).path.anchor) := le_max_right _ _
      linarith [hc₀Early]
    · have hqN : N ≤ q := Nat.le_of_not_lt hq
      rw [hXlate q hqN]
      have hanchorOffset := hM' q
      rw [hnextParent] at hanchorOffset
      linarith [hc₀Late]

  have hscales : 1 < m := by omega
  let extra : RateExpression m × ℝ := (.sinceAnchor, c₀)
  let far : RateThreshold m := ⟨P.coupling.control.far.threshold.comparisons ++ [extra]⟩
  have hgate : familyGate P.source.family far := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact P.coupling.control.far.expressions e he
    · have heExtra : e = extra := by simpa using he
      subst e
      obtain ⟨t, ht, hclock⟩ := P.clock
      exact ⟨t, ht, hclock.symm⟩

  refine ⟨far, X, hgate, hXnarrow, hXanchor, hXready, ?_⟩
  intro q u hready
  have hclock : c₀ ≤ u - (P.source.family.test q).path.anchor := by
    have h := hready extra (by simp [far, extra])
    simpa [extra, RateExpression.eval] using h
  have hstartAnchor : (P.member q).test.path.start <
      (P.source.family.test q).path.anchor := by
    obtain ⟨_, _, _, _, hanchor, _⟩ := hparentPath q
    rw [← hanchor]
    exact (P.member q).test.path.anchor_after_start
  have hstart : (P.member q).test.path.start < u := by
    have hparentLt : (P.source.family.test q).path.anchor < u := by
      linarith [hclock, hc₀One]
    exact lt_trans hstartAnchor hparentLt
  have hXplus : X q + 1 ≤ u := by
    linarith [hXbound q]
  have hbase : P.coupling.control.far.threshold.Ready
      (P.source.family.test q).path u := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inl he))
  have hdom : ∀ e ∈ (P.member q).control.far.threshold.comparisons,
      ∃ t ∈ P.coupling.control.far.threshold.comparisons,
        e.1 = t.1 ∧ e.2 ≤ t.2 := by
    intro e he
    rw [P.coupling.far q] at he
    exact ⟨e, he, rfl, le_rfl⟩
  have hmemberControl := Hilbert16.ZeroTargets.oldReady_of_samePath
    (hparentPath q) P.coupling.control.far.threshold
    (P.member q).control.far.threshold hdom u hbase
  exact ⟨hstart, hXplus, hmemberControl⟩

/-- The transported earlier-child upgrade keeps the next prefix family's history and contour level.
Source: 03-separation.tex:901 to 907, 1065–1116, 1243–1256. -/
theorem exists_uniform_upgrade_transport_withDonor {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (hnarrow : ∃ K T : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ max ((P'.source.family.test q).workingAnchor + K) T)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ Uchild : UniformChildUpgrade P c, ∀ q,
      (Uchild.upgrade q).contourHistory = P'.source.history q ∧
      (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  have hmemberPath (q : ℕ) :
      SamePacketPath (P.member q).test (P'.source.family.test q) := by
    have hnextPath : SamePacketPath (P.member q).test (P'.member q).test := by
      have h := (I q).same_path
      rwa [hnext q] at h
    exact samePacketPath_family_of_heq hnextPath
      (P'.coupling.selection.request q) (P'.coupling.selection.tests q)

  obtain ⟨far, X, hgate, hXnarrow, hXanchor, hXready, hfarReady⟩ :=
    exists_uniform_upgrade_far_local P hp P' hmemberPath B hnarrow upgrade

  have hmemberTransport (q : ℕ) :=
    uniform_member_transport_far P hp P' B upgrade q (hmemberPath q) (X q)
      (hXnarrow q) (hXanchor q) (fun u hu => hXready q u hu)
  choose farQ hfarQ_to hfarQ_rooms hfarQ_upgrade using hmemberTransport

  have hmemberUpgrade (q : ℕ) :=
    uniform_member_upgrade_withContourLevel P c hp below P' I hnext B upgrade zero q (farQ q)
      (hfarQ_rooms q) (hfarQ_upgrade q)
  choose U hU using hmemberUpgrade

  have hUconstant (q : ℕ) := (hU q).1
  have hUprecision (q : ℕ) := (hU q).2.1
  have hUfar (q : ℕ) := (hU q).2.2.1
  have hUcontour (q : ℕ) := (hU q).2.2.2.1
  have hUepsilon (q : ℕ) := (hU q).2.2.2.2.1
  have hUerror (q : ℕ) := (hU q).2.2.2.2.2.1
  have hUbound (q : ℕ) := (hU q).2.2.2.2.2.2.1
  have hUweight (q : ℕ) := (hU q).2.2.2.2.2.2.2.1
  have hUpolylog (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.1
  have hUbuffer (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.1
  have hUlevel (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2

  have hconstant (q : ℕ) : (U q).constant ≤ upgrade.constant := by
    rw [hUconstant q]
  have hprecision (q : ℕ) : upgrade.precision ≤ (U q).precision := by
    rw [hUprecision q]
  have hcontour (q : ℕ) : (U q).contourHistory = P'.source.history q := by
    exact hUcontour q
  have hepsilon (q : ℕ) :
      (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon := by
    exact hUepsilon q
  have herror (q : ℕ) :
      (U q).selected.geometry.error = (B.narrowing q).geometry.error := by
    exact hUerror q
  have hbound (q : ℕ) :
      (U q).selected.geometry.constant = (B.narrowing q).geometry.constant := by
    exact hUbound q
  have hweight (q : ℕ) :
      (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight := by
    exact hUweight q
  have hpolylog (q : ℕ) :
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower := by
    exact hUpolylog q
  have hbuffer (q : ℕ) :
      (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
    exact hUbuffer q
  have hready (q : ℕ) (u : ℝ)
      (hu : far.Ready (P.source.family.test q).path u) :
      (U q).far.threshold.Ready (P.member q).test.path u := by
    obtain ⟨hstart, hX, hcontrol⟩ := hfarReady q u hu
    have hmember := hfarQ_to q u hstart hX hcontrol
    rw [hUfar q]
    exact hmember

  obtain ⟨Uchild, hUchild⟩ :=
    uniform_child_upgrade_of_members P hp P' B hB U upgrade.constant upgrade.precision
      upgrade.precision_positive hconstant hprecision hcontour hepsilon herror hbound hweight
      hpolylog hbuffer far hgate hready
  refine ⟨Uchild, fun q => ?_⟩
  rw [hUchild q]
  exact ⟨hcontour q, hUlevel q⟩

/-- A family upgrade of the next family of a uniform child transition gives uniform earlier-child
upgrades. Source: 03-separation.tex:901 to 907, 1045–1058, 1065–1116, 1243–1256, 1336–1427. -/
theorem exists_uniform_upgrade_transport {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (hnarrow : ∃ K T : ℝ, ∀ q,
      (B.narrowing q).geometry.commonStart ≤ max ((P'.source.family.test q).workingAnchor + K) T)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    Nonempty (UniformChildUpgrade P c) := by
  obtain ⟨Uchild, _⟩ :=
    exists_uniform_upgrade_transport_withDonor P c hp below P' I hnext B hB hnarrow upgrade zero
  exact ⟨Uchild⟩

end Hilbert16.Separation
