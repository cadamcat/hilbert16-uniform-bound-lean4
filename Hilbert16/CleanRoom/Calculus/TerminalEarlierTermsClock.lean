import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberEarlierTerms
import Hilbert16.CleanRoom.Calculus.TerminalEarlierCollarClock
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformEarlierCollarPlacement
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The common clock of the weighted earlier children -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private readyFilter_of_atTop samePacketPath_of_heq_left samePacketPath_trans samePacketPath_symm
  ready_of_same_path earlier_one_child_on_collar_uniform
  from Hilbert16.CleanRoom.Calculus.NumberEarlierTerms

/-- A common clock bound for the earlier upgrades and a bound on the old
working-anchor offset give a clock bound for their weighted terms. The
angle cap is read on the actual successor collars.
Source: `03-separation.tex:91–112,1065–1102,1378–1380`. -/
theorem uniform_earlier_child_terms_decay_clockWithin {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (epsilon : S'.geometry.epsilon p ≤ ε) (horder : 2 ≤ R''.taylorOrder)
    {anchorOffset upgradeClock : ℝ} (anchor : ∀ q,
      (P.source.family.test q).workingAnchor ≤ (P.source.family.test q).path.anchor + anchorOffset)
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ upgradeClock)
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    let cmax := max (anchorOffset + shift + R''.backstep + 2) upgradeClock
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in readyFilter S'.family,
      (S'.family.test x.1).path.anchor + cmax ≤ x.2 → ∀ sign (b' : ℝ),
      b' ∈ earlierChildSet C p ell a →
      ∀ z ∈ ((S'.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
      z ∈ (S'.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) b') →
        ‖Complex.exp (((a - b' : ℝ) : ℂ) *
            (((S'.family.test x.1).geometry.determination sign p).scale p z)) *
          ((S'.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) b')).jet
            [] z‖ ≤
        K * Real.exp (-κ * (S'.family.test x.1).path.joinCost p x.2) := by
  classical
  let S := earlierChildSet C p ell a
  have hS : S.Finite := earlierChildSet_finite C p ell a
  let konst : ℝ → ℝ := fun child =>
    if hc : child ∈ S then (U child hc).constant else 1
  let prec : ℝ → ℝ := fun child =>
    if hc : child ∈ S then (U child hc).precision else 1
  let ts := hS.toFinset
  have hmemberEpsilon (q : ℕ) : (S'.family.test q).geometry.epsilon p ≤ ε :=
    (S'.controls.epsilon_fixed q p).trans_le epsilon
  have hm : 1 < m := by have hp' := p.isLt; omega
  obtain ⟨K, hK, hKge⟩ : ∃ K : ℝ, 0 < K ∧ ∀ child (hc : child ∈ S),
      (U child hc).constant ≤ K := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨child, hc⟩ := hne
        exact ⟨child, hS.mem_toFinset.mpr hc⟩
      let img := ts.image konst
      have himg : img.Nonempty := by
        obtain ⟨child, hc⟩ := hts
        exact ⟨konst child, Finset.mem_image.mpr ⟨child, hc, rfl⟩⟩
      let Kmax := img.max' himg
      have hKmax : 0 < Kmax := by
        unfold Kmax
        obtain ⟨child, hc, hcEq⟩ := Finset.mem_image.mp (img.max'_mem himg)
        have hcS : child ∈ S := hS.mem_toFinset.mp hc
        have hconst : konst child = (U child hcS).constant := by
          simp [konst, dite_eq_left hcS]
        rw [← hcEq, hconst]
        have hpositive : 0 < ((U child hcS).upgrade 0).constant :=
          ((U child hcS).upgrade 0).constant_positive
        exact lt_of_lt_of_le hpositive ((U child hcS).constant_bound 0)
      refine ⟨Kmax, hKmax, ?_⟩
      intro child hc
      have hcF : child ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : konst child ∈ img := Finset.mem_image.mpr ⟨child, hcF, rfl⟩
      have hle : konst child ≤ Kmax := by
        unfold Kmax
        exact Finset.le_max' img (konst child) hmem
      simpa [konst, dite_eq_left hc] using hle
    · exact ⟨1, by norm_num, fun child hc => (hne ⟨child, hc⟩).elim⟩
  set c : ℝ := κ with hcdef
  have hc : 0 < c := hκ
  have hcge : ∀ child (hc : child ∈ S), c ≤ (5 / 8) * (U child hc).precision := hκU
  have herrAtTop : ∀ᶠ u in atTop, S'.family.geometry_error.value u ≤ 1 / 8 := by
    have hlt : ∀ᶠ u in atTop, S'.family.geometry_error.value u < 1 / 8 :=
      (tendsto_order.mp S'.family.geometry_error.tends_zero).2
        ((1 : ℝ) / 8) (by norm_num)
    exact hlt.mono fun _ hu => hu.le
  have herr := readyFilter_of_atTop S'.family herrAtTop
  let cmax := max (anchorOffset + shift + R''.backstep + 2) upgradeClock
  have hclock child (hc : child ∈ S) :
      max (anchorOffset + shift + R''.backstep + 2) (clockValue (U child hc).far) ≤ cmax :=
    max_le_max le_rfl (earlierClock child hc)
  have hplacement : ∀ᶠ x in readyFilter S'.family,
      ∀ child ∈ S, ∀ hc : child ∈ S, (S'.family.test x.1).path.anchor + cmax ≤ x.2 →
        ∀ sign (z : ℂ), z.re = x.2 →
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
        z ∈ (((U child hc).upgrade x.1).selected.geometry.room sign p).fringe ∧
          (((U child hc).upgrade x.1).selected.geometry.room sign p).good z.re +
            (((U child hc).upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
              signedHeight sign z := by
    rw [Filter.eventually_all_finite hS]
    intro child hchild
    have angles : 2 * S'.geometry.epsilon p ≤ (U child hchild).epsilon :=
      (mul_le_mul_of_nonneg_left epsilon (by norm_num)).trans (hsmall child hchild).1
    filter_upwards [uniform_earlier_collar_placement_at P (U child hchild) S'
      hshift hrel hexpr horder angles hm anchor] with x hx
    intro hc hxc sign z hre hz
    have hproof : hc = hchild := Subsingleton.elim _ _
    subst hc
    exact hx (((add_le_add_iff_left _).2 (hclock child hchild)).trans hxc) sign z hre hz
  have hfar : ∀ᶠ x in readyFilter S'.family,
      ∀ child ∈ S, ∀ hc : child ∈ S, (S'.family.test x.1).path.anchor + cmax ≤ x.2 →
        (U child hc).far.Ready (S'.family.test x.1).path x.2 := by
    rw [Filter.eventually_all_finite hS]
    intro child hchild
    filter_upwards [uniform_child_far_ready P (U child hchild) S' hexpr] with x hx
    intro hc hxc
    have hproof : hc = hchild := Subsingleton.elim _ _
    subst hc
    exact hx (le_trans ((add_le_add_iff_left _).2 ((earlierClock child hchild).trans (le_max_right _ _))) hxc)
  refine ⟨K, hK, ?_⟩
  filter_upwards [herr, hplacement, hfar] with x hxErr hxPlacement₀ hxFar₀
  intro hxc sign child hcS z hz hre hdom
  have hxPlacement : ∀ child ∈ S, ∀ hc : child ∈ S, ∀ sign (z : ℂ), z.re = x.2 →
      z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
      z ∈ (((U child hc).upgrade x.1).selected.geometry.room sign p).fringe ∧
        (((U child hc).upgrade x.1).selected.geometry.room sign p).good z.re +
          (((U child hc).upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z :=
    fun child h hc => hxPlacement₀ child h hc hxc
  have hxFar : ∀ child ∈ S, ∀ hc : child ∈ S,
      (U child hc).far.Ready (S'.family.test x.1).path x.2 :=
    fun child h hc => hxFar₀ child h hc hxc
  have hlt : child < a := Set.mem_Iio.mp hcS.2
  let G := P.member x.1
  let Uc := U child hcS
  let E := Uc.upgrade x.1
  let T := S'.family.test x.1
  have hmemberPath : SamePacketPath G.test (P.source.family.test x.1) :=
    samePacketPath_of_heq_left (P.coupling.selection.request x.1)
      (P.coupling.selection.tests x.1)
  have hpath : SamePacketPath G.test T := samePacketPath_trans hmemberPath (hrel x.1).1
  have hlifts : (S'.evaluation x.1).lift = (G.evaluation ()).lift := by
    calc (S'.evaluation x.1).lift = (P.source.evaluation x.1).lift :=
          (hrel x.1).2.2.1
      _ = (G.evaluation ()).lift := (P.coupling.selection.lifts x.1).symm
  have herrz : T.geometry.error.value z.re ≤ 1 / 8 := by
    have hzstart : T.path.start < x.2 := by
      have hzroom : (T.geometry.room sign p).start < x.2 := by
        simpa [T, hre] using hz.1.1
      rw [T.geometry.common_start sign p] at hzroom
      exact lt_of_le_of_lt T.geometry.path_start hzroom
    have herrBase : T.geometry.error.value x.2 ≤ 1 / 8 := by
      have h := hxErr hzstart
      exact (S'.family.geometry_error_bound x.1 x.2 (by
        rw [← hre]
        exact T.cut_le_re_of_mem_room hz.1)).trans h
    simpa [hre] using herrBase
  have hplace := hxPlacement child hcS hcS sign z hre hz
  have hfarMember : Uc.far.Ready (P.source.family.test x.1).path z.re := by
    have hfarAtX := ready_of_same_path (samePacketPath_symm (hrel x.1).1) Uc.far x.2
      (hxFar child hcS hcS)
    simpa [hre] using hfarAtX
  have hready : E.far.threshold.Ready G.test.path z.re :=
    Uc.far_ready x.1 z.re hfarMember
  have hmemberEps : T.geometry.epsilon p ≤ ε := hmemberEpsilon x.1
  have habsorb : 4 * (a - child) * T.geometry.epsilon p ≤ E.precision := by
    have hcoef : 0 ≤ 4 * (a - child) := by nlinarith
    calc 4 * (a - child) * T.geometry.epsilon p ≤ 4 * (a - child) * ε :=
          mul_le_mul_of_nonneg_left hmemberEps hcoef
      _ ≤ Uc.precision := (hsmall child hcS).2
      _ ≤ E.precision := Uc.precision_bound x.1
  have hone := earlier_one_child_on_collar_uniform hp G a child hlt E T
    (S'.evaluation x.1) hpath hlifts habsorb sign z hz herrz hplace.1 hplace.2 hready hdom
  let J := T.path.joinCost p x.2
  have hJeq : T.path.joinCost p z.re = J := by simp [J, hre]
  have hstart : (T.geometry.room sign p).start < x.2 := by
    simpa [T, hre] using hz.1.1
  have hrate : 0 < T.path.rate p x.2 := T.geometry.rates_positive sign p x.2 hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hprec : c ≤ (5 / 8) * E.precision := by
    calc c ≤ (5 / 8) * Uc.precision := hcge child hcS
      _ ≤ (5 / 8) * E.precision :=
        mul_le_mul_of_nonneg_left (Uc.precision_bound x.1) (by norm_num)
  have hdecay : -(5 / 8) * E.precision * J ≤ -c * J := by
    have hmul : c * J ≤ (5 / 8) * E.precision * J :=
      mul_le_mul_of_nonneg_right hprec hJnonneg
    linarith
  have hconst : E.constant ≤ K := (Uc.constant_bound x.1).trans (hKge child hcS)
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) *
        (T.geometry.determination sign p).scale p z) *
        ((S'.evaluation x.1).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖
      ≤ E.constant * Real.exp (-(5 / 8) * E.precision * J) := by
        simpa [T, J, hJeq] using hone
    _ ≤ E.constant * Real.exp (-c * J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay) E.constant_positive.le
    _ ≤ K * Real.exp (-c * J) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

#print axioms uniform_earlier_child_terms_decay_clockWithin

end Hilbert16.CleanRoom
