import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformCollarClears
import Hilbert16.Separation.Pending.UniformEarlierCollarPlacement
import Hilbert16.Separation.Pending.UniformGoodsUnderSides
import Hilbert16.Separation.Pending.UniformLogSensitivity
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # A numerical clock for the comparison with earlier children

The placement of the successor collar needs the old working-anchor offset,
the actual advance and the clock comparisons of the earlier child's
upgrade. The relative position allowance is explicit in these data.
Source: `03-separation.tex:91–112,1065–1092,1335–1392`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private path_eq_of_heq room_domain_eq_of_heq background_eq_of_heq background_cubic
  abs_deriv_background rateExpression_eval_eq_of_referenceLog commonStart_eq_of_heq samePacketPath_of_heq_left
  SamePacketPath.symm SamePacketPath.trans
  from Hilbert16.Separation.Pending.UniformEarlierCollarPlacement

open scoped Topology
theorem uniform_earlier_collar_placement_at {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (Uc : UniformChildUpgrade P c)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (horder : 2 ≤ R''.taylorOrder) (heps : 2 * S'.geometry.epsilon p ≤ Uc.epsilon)
    (hm : 1 < m) {Manch : ℝ} (hManch : ∀ q,
      (P.source.family.test q).workingAnchor ≤ (P.source.family.test q).path.anchor + Manch) :
    ∀ᶠ x in readyFilter S'.family, (S'.family.test x.1).path.anchor +
        max (Manch + shift + R''.backstep + 2) (clockValue Uc.far) ≤ x.2 →
      ∀ sign (z : ℂ), z.re = x.2 →
      z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
      z ∈ ((Uc.upgrade x.1).selected.geometry.room sign p).fringe ∧
        ((Uc.upgrade x.1).selected.geometry.room sign p).good z.re +
          ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z := by
  classical
  let A : ControlledPacketTests F b R'' ℕ := S'.family
  -- one position after the anchor: the member starts of the successor and the clock positions of
  -- the selected upgrades' far threshold (the upgrades hold a fixed margin past their anchors)
  have hManch0 : 0 ≤ Manch := by
    have h1 := hManch 0
    have h2 := (P.source.family.test 0).working_anchor_after_tuning
    linarith
  let ca : ℝ := Manch + shift + R''.backstep + 2
  have hca : 0 < ca := by
    have hbs := R''.backstep_nonnegative
    unfold ca
    linarith
  let c : ℝ := max ca (clockValue Uc.far)
  apply Filter.eventually_inf_principal.mp
  let Fl : Filter (ℕ × ℝ) := readyFilter A ⊓ 𝓟 {x | (A.test x.1).path.anchor + c ≤ x.2}
  change ∀ᶠ x in Fl, _
  have hFle : Fl ≤ readyFilter A := inf_le_left
  have hpos : ∀ᶠ x in Fl, (A.test x.1).path.anchor + c ≤ x.2 :=
    mem_inf_of_right (mem_principal_self _)
  have hmem : 0 < m := p.pos
  -- paths: the successor member, the source member and the contour state agree
  have hmemSrc : ∀ q, SamePacketPath (P.member q).test (P.source.family.test q) :=
    fun q => samePacketPath_of_heq_left (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have hcontA : ∀ q, SamePacketPath (P.source.family.test q)
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()) := by
    intro q
    exact SamePacketPath.symm (SamePacketPath.trans
      (SamePacketPath.symm ((Uc.upgrade q).contour_path)) (hmemSrc q))
  have hfl : ∀ q, (A.test q).path.freeLog =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.freeLog :=
    fun q => ((hrel q).1).1.symm.trans (hcontA q).1
  have hlog : ∀ q, (A.test q).path.referenceLog =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.referenceLog :=
    fun q => ((hrel q).1).2.1.symm.trans (hcontA q).2.1
  have hbg : ∀ q, (A.test q).path.referenceBackground =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.referenceBackground :=
    fun q => ((hrel q).1).2.2.1.symm.trans (hcontA q).2.2.1
  have hpathC : ∀ q,
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path =
      (Uc.contour.test q).path :=
    fun q => path_eq_of_heq (Uc.contour_request q) (Uc.contour_test q)
  have hbgC : ∀ q, (A.test q).path.referenceBackground =
      (Uc.contour.test q).path.referenceBackground :=
    fun q => (hbg q).trans (congrArg FreePath.referenceBackground (hpathC q))
  -- the cubic background comparison with one constant
  let Lc : ℝ := ((R''.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
    ((Uc.contourRequest.taylorOrder + 1 : ℕ) : ℝ) * Uc.contour.commonBound
  have hL0 : 0 ≤ Lc := by
    have h1 : (0 : ℝ) ≤ A.commonBound := A.commonBound_positive.le
    have h2 : (0 : ℝ) ≤ Uc.contour.commonBound := Uc.contour.commonBound_positive.le
    unfold Lc
    positivity
  have hdiff : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((Uc.upgrade q).selected.geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖((Uc.upgrade q).selected.geometry.determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ Lc * |z.im| ^ 3 := by
    intro q sign j l z hzA hzG hv
    have hzState : z ∈ (((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test
        ()).geometry.room sign j).domain :=
      (Uc.upgrade q).selected.domains sign j hzG
    have hzC : z ∈ ((Uc.contour.test q).geometry.room sign j).domain := by
      rw [← room_domain_eq_of_heq (Uc.contour_request q) (Uc.contour_test q) sign j]
      exact hzState
    have hN' : 2 ≤ Uc.contourRequest.taylorOrder := by
      rw [← Uc.contour_request q]
      exact (Uc.upgrade q).contour_order
    have hcubic := background_cubic (l := l) A q Uc.contour q hmem horder hN' (hbgC q) hzA hzC hv
    rw [(Uc.upgrade q).selected.backgrounds sign j,
      background_eq_of_heq (Uc.contour_request q) (Uc.contour_test q) sign j, norm_sub_rev]
    exact hcubic
  have hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ A.commonBound :=
    fun q i u hu => abs_deriv_background A q hmem i hu
  obtain ⟨Csens, hCpos, hsens⟩ :=
    uniform_log_sensitivity A (fun q => (Uc.upgrade q).selected.geometry) hfl hlog hL0 hdiff hM
      Uc.selectedError Uc.selected_bound Uc.selected_polylog Uc.selected_error
  -- the anchor position of the successor family, below the time
  have hclock : ∀ᶠ x in Fl, (A.test x.1).path.anchor + ca ≤ x.2 :=
    hpos.mono fun x hx => le_trans (by linarith [le_max_left ca (clockValue Uc.far)]) hx
  have hsrcstart : ∀ᶠ x in Fl,
      (P.source.family.test x.1).geometry.commonStart < x.2 := by
    filter_upwards [hclock] with x hx
    apply (P.source.family.test x.1).commonStart_lt_workingAnchor.trans_le
    refine (hManch x.1).trans ?_
    rw [((hrel x.1).1).2.2.2.2.1]
    change (S'.family.test x.1).path.anchor + ca ≤ x.2 at hx
    dsimp [ca] at hx
    linarith [R''.backstep_nonnegative]
  -- far readiness of the selected upgrades, on the source paths
  have hfar : ∀ᶠ x in Fl, Uc.far.Ready (P.source.family.test x.1).path x.2 := by
    have hgate : familyGate A Uc.far := by
      intro e he
      obtain ⟨t, ht, hte⟩ := Uc.far_gate e he
      obtain ⟨t', ht', ht'e⟩ := hexpr t ht
      exact ⟨t', ht', hte.trans ht'e⟩
    have hwithin : ∀ᶠ x in Fl, Uc.far.Ready (A.test x.1).path x.2 := by
      filter_upwards [(uniform_child_far_ready P Uc S' hexpr).filter_mono hFle, hpos] with x hx hxc
      exact hx (le_trans (by linarith [le_max_right ca (clockValue Uc.far)]) hxc)
    filter_upwards [hwithin] with x hx e he
    obtain ⟨q, u⟩ := x
    have heq := rateExpression_eval_eq_of_referenceLog (P := (A.test q).path)
      (Q := (P.source.family.test q).path) ((hrel q).1).2.1.symm ((hrel q).1).2.2.2.2.1.symm
      e.1 u
    rw [← heq]
    exact hx e he
  -- starts of the member rooms and of the selected rooms
  have hAstarts : ∀ᶠ x in Fl, ∀ sign (i : Fin m),
      ((A.test x.1).geometry.room sign i).start < x.2 := by
    filter_upwards [hclock] with x hcl
    intro sign i
    rw [(A.test x.1).geometry.common_start]
    apply (S'.family.test x.1).commonStart_lt_workingAnchor.trans_le
    change (S'.family.test x.1).path.anchor + ca ≤ x.2 at hcl
    dsimp [ca] at hcl
    linarith [(hrel x.1).2.1, hManch x.1, ((hrel x.1).1).2.2.2.2.1, R''.backstep_nonnegative]
  have hselstart : ∀ᶠ x in Fl, ∀ sign (i : Fin m),
      ((Uc.upgrade x.1).selected.geometry.room sign i).start < x.2 := by
    filter_upwards [hfar, hsrcstart] with x hxf hxs sign i
    refine (Uc.upgrade x.1).selected_ready x.2 ?_ ?_ sign i
    · rw [commonStart_eq_of_heq (P.coupling.selection.request x.1) (P.coupling.selection.tests x.1)]
      exact hxs
    · exact Uc.far_ready x.1 x.2 hxf
  have hstartAll : ∀ (j : Fin m), ∀ᶠ x in Fl, ∀ sign (i : Fin m), i ≤ j →
      ((A.test x.1).geometry.room sign i).start < x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign i).start < x.2 := by
    intro j
    filter_upwards [hAstarts, hselstart] with x h1 h2 sign i _
    exact ⟨h1 sign i, h2 sign i⟩
  -- the common parameters
  let ε₀ : ℝ := Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ (fun i => S'.controls.epsilon i)
  have hε₀pos : 0 < ε₀ :=
    (Finset.lt_inf'_iff ⟨p, Finset.mem_univ p⟩).2 (fun i _ => S'.controls.epsilon_positive i)
  have hε₀le : ∀ i : Fin m, ε₀ ≤ S'.controls.epsilon i :=
    fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let εlow : ℝ := min Uc.epsilon ε₀
  have hεlow : 0 < εlow := lt_min Uc.epsilon_positive hε₀pos
  have hεA : ∀ q (i : Fin m), i ≤ p → εlow ≤ (A.test q).geometry.epsilon i := by
    intro q i _
    have h1 : εlow ≤ ε₀ := min_le_right _ _
    rw [S'.controls.epsilon_fixed q i]
    exact h1.trans (hε₀le i)
  have hεG : ∀ q (i : Fin m), i ≤ p →
      εlow ≤ ((Uc.upgrade q).selected.geometry).epsilon i := by
    intro q i hi
    have h1 : εlow ≤ Uc.epsilon := min_le_left _ _
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact h1.trans (Uc.epsilon_inner q i hlt)
    · subst heq; exact h1.trans (Uc.epsilon_bound q)
  have hεGp : ∀ q, εlow ≤ ((Uc.upgrade q).selected.geometry).epsilon p := fun q => hεG q p le_rfl
  have hepsq : ∀ q, 2 * (A.test q).geometry.epsilon p ≤
      ((Uc.upgrade q).selected.geometry).epsilon p := by
    intro q
    rw [S'.controls.epsilon_fixed q p]
    exact heps.trans (Uc.epsilon_bound q)
  have hW : ∀ q, ((Uc.upgrade q).selected.geometry).sideWeight ≤
      max S'.controls.sideWeight Uc.selectedBound :=
    fun q => (Uc.selected_weight q).trans (le_max_right _ _)
  have hWA : ∀ q, (A.test q).geometry.sideWeight ≤
      max S'.controls.sideWeight Uc.selectedBound :=
    fun q => (S'.controls.side_weight_bound q).trans (le_max_left _ _)
  -- goods under sides at every band below `p`
  have hunder : ∀ᶠ x in Fl, ∀ sign (i : Fin m), i ≤ p →
      ((A.test x.1).geometry.room sign i).good x.2 <
        ((Uc.upgrade x.1).selected.geometry.room sign i).side x.2 ∧
      ((Uc.upgrade x.1).selected.geometry.room sign i).good x.2 <
        ((A.test x.1).geometry.room sign i).side x.2 := by
    have hall : ∀ (i : {i : Fin m // i ≤ p}), ∀ᶠ x in Fl, ∀ sign,
        ((A.test x.1).geometry.room sign i.1).good x.2 <
          ((Uc.upgrade x.1).selected.geometry.room sign i.1).side x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign i.1).good x.2 <
          ((A.test x.1).geometry.room sign i.1).side x.2 := by
      intro i
      exact uniform_goods_under_sides (A := A) (hl := hFle) (G1 := fun q => (Uc.upgrade q).selected.geometry)
        (fun q => (hlog q).symm) i.1 (e := Uc.selectedError) (K := Uc.selectedBound)
        (W := max S'.controls.sideWeight Uc.selectedBound) (εlow := εlow)
        (N := Uc.selectedPolylog) Uc.selected_bound hW hWA Uc.selected_polylog
        Uc.selected_error hεlow (fun q i' hi' => hεA q i' (hi'.trans i.2))
        (fun q i' hi' => hεG q i' (hi'.trans i.2)) (hstartAll i.1) hCpos.le (hsens.filter_mono hFle)
    filter_upwards [Filter.eventually_all.mpr hall] with x hx sign i hi
    exact hx ⟨i, hi⟩ sign
  -- the collars clear
  have hstartp : ∀ᶠ x in Fl, ∀ sign,
      ((A.test x.1).geometry.room sign p).start < x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign p).start < x.2 := by
    filter_upwards [hstartAll p] with x hx sign
    exact hx sign p le_rfl
  have hclear := uniform_collar_clears (A := A) (hl := hFle) (G1 := fun q => (Uc.upgrade q).selected.geometry)
    (fun q => (hlog q).symm) p (e := Uc.selectedError) (K := Uc.selectedBound)
    (W := max S'.controls.sideWeight Uc.selectedBound) (εlow := εlow)
    (N := Uc.selectedPolylog) Uc.selected_bound hW hWA Uc.selected_polylog Uc.selected_error
    hεlow hεGp hepsq hstartp hCpos.le (hsens.filter_mono hFle) hunder (fun q => hεA q p le_rfl)
  -- the final placement paragraph
  filter_upwards [hclear, hselstart] with x hxc hxs
  intro sign z hre hz
  set v : ℝ := signedHeight sign z with hv
  have habs : |v - ((A.test x.1).geometry.room sign p).good x.2| <
      ((A.test x.1).geometry.room sign p).collarWidth x.2 := by
    simpa [v, hre] using hz.2
  rcases abs_lt.mp habs with ⟨hlowv, hupv⟩
  have hstartG : ((Uc.upgrade x.1).selected.geometry.room sign p).start < x.2 := hxs sign p
  obtain ⟨hloword, -, hupord⟩ :=
    ((Uc.upgrade x.1).selected.geometry.room sign p).ordered x.2 hstartG
  have hcw := ((Uc.upgrade x.1).selected.geometry.room sign p).collar_positive x.2 hstartG
  have hsw := ((Uc.upgrade x.1).selected.geometry.room sign p).side_positive x.2 hstartG
  have habove : ((Uc.upgrade x.1).selected.geometry.room sign p).good x.2 +
      ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth x.2 < v := by
    have h := (hxc sign).1
    linarith
  have hbelow : v < ((Uc.upgrade x.1).selected.geometry.room sign p).side x.2 := by
    have h := (hxc sign).2
    linarith
  have hdomL : ((Uc.upgrade x.1).selected.geometry.room sign p).lower x.2 < v := by linarith
  have hdomU : v < ((Uc.upgrade x.1).selected.geometry.room sign p).upper x.2 := by linarith
  have hfrL : ((Uc.upgrade x.1).selected.geometry.room sign p).good x.2 -
      ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth x.2 < v := by linarith
  refine ⟨?_, ?_⟩
  · simp only [BandRoom.fringe, BandRoom.domain, Set.mem_ofPred_eq]
    rw [hre]
    exact ⟨⟨hstartG, hdomL, hdomU⟩, hfrL, hbelow.le⟩
  · rw [hre]
    simpa [hv] using habove

#print axioms uniform_earlier_collar_placement_at

end Hilbert16.CleanRoom
