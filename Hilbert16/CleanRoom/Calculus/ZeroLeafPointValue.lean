import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.DeletedChildUpgrades
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The deleted children of a member at a point, from the zero-leaf chain

At a point of a member of a family, the value of a deleted child of the zero prefix is read from the zero-leaf chain
along a certified family through the point. A label which is not a child of the tree has the zero insertion as its raw
function, so its value vanishes wherever it is evaluated. A child upgraded along the chain is bounded at the point by
the common constant and precision of the upgrade, once the point lies on the selected fringe above its collar and the
far threshold of the upgrade is ready there: the chain's member has the input, the lift and the reference logarithms
of the certified test, and these are those of the member of the family at the point.
Source: `03-separation.tex:91–112,1065–1116,1336–1427`; `04-calculus.tex:494–509`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- **An absent child vanishes.** The raw of a label which is not a child of the tree has value zero wherever it is
evaluated. -/
theorem absentChild_value_eq_zero {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) {a : ℝ} (ha : a ∉ C.tree.children sign j α) {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.child j α a)) :
    (E.raw sign (PacketLabel.child j α a)).jet [] z = 0 := by
  obtain ⟨W, r, -, zW, -, rep⟩ := (E.raw sign (PacketLabel.child j α a)).locally_represented z hz
  obtain ⟨hdom, hjet⟩ := rep z ⟨zW, hz⟩
  have h0 : (E.raw sign (PacketLabel.child j α a)).jet [] z =
      (C.raw sign (PacketLabel.child j α a)).value r (T.input z) := hjet []
  rw [h0]
  exact C.absent_raw sign j α a ha r _ hdom

/-- Tests equal up to their requests have the same inputs. -/
theorem input_eq_of_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (h : HEq T T') : T.input = T'.input := by
  subst hR
  rw [eq_of_heq h]

/-- Tests equal up to their requests have the same paths. -/
theorem path_eq_of_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (h : HEq T T') : T.path = T'.path := by
  subst hR
  rw [eq_of_heq h]

section Member

variable {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The selected prefix of a member of a uniform prefix family has the input of the family's member. -/
theorem UniformPrefixFamily.member_input (P : UniformPrefixFamily D p ell) (q : ℕ) :
    (P.member q).test.input = (P.source.family.test q).input := by
  show ((D.pathSupply.state (P.member q).history).family.test ()).input = _
  rw [P.coupling.history q]
  exact input_eq_of_heq (P.source.request q) (P.source.tests q)

/-- The selected prefix of a member of a uniform prefix family has the path of the family's member. -/
theorem UniformPrefixFamily.member_path (P : UniformPrefixFamily D p ell) (q : ℕ) :
    (P.member q).test.path = (P.source.family.test q).path := by
  show ((D.pathSupply.state (P.member q).history).family.test ()).path = _
  rw [P.coupling.history q]
  exact path_eq_of_heq (P.source.request q) (P.source.tests q)

/-- The selected prefix of a member of a uniform prefix family has the lifts of the family's member. -/
theorem UniformPrefixFamily.member_lift (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ((P.member q).evaluation ()).lift = (P.source.evaluation q).lift := by
  show ((D.pathSupply.state (P.member q).history).evaluation ()).lift = _
  rw [P.coupling.history q]
  exact P.source.lifts q

/-- Read the value of an earlier-child upgrade on another test at the
same input, lift and join cost. -/
theorem EarlierChildUpgrade.value_le_at {V : PacketPathSupply C D}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ} (U : EarlierChildUpgrade G c)
    (hp : p.val + 1 < m) (sign : Bool) {R : PacketRequest m n k b} {O : PacketTest F n b R}
    (EO : PacketEvaluation C O) {z : ℂ}
    (input : G.test.input z = O.input z) (lift : (G.evaluation ()).lift = EO.lift)
    (refLog : G.test.path.referenceLog p z.re = O.path.referenceLog p z.re)
    (rate : G.test.path.rate p z.re = O.path.rate p z.re)
    (hzO : z ∈ EO.domain sign (PacketLabel.child p (prefixCoefficients ell p) c))
    (hz : z ∈ (U.selected.geometry.room sign p).fringe)
    (hheight : (U.selected.geometry.room sign p).good z.re +
      (U.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : U.far.threshold.Ready G.test.path z.re) :
    ‖(EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z‖ ≤
      U.constant * Real.exp (-U.precision * O.path.joinCost p z.re) := by
  have hcostEq : G.test.path.joinCost p z.re = O.path.joinCost p z.re := by
    unfold FreePath.joinCost FreePath.scale
    rw [refLog, rate]
  have hdom : z ∈ U.domain sign := U.covers_fringe sign z hz hheight hready
  have hliftM : ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift =
      (G.evaluation ()).lift sign ⟨p.val + 1, hp⟩ :=
    (G.evaluation ()).raw_lift sign ⟨p.val + 1, hp⟩ (Fin.snoc (prefixCoefficients ell p) c)
  have hliftO : (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift = EO.lift sign ⟨p.val + 1, hp⟩ :=
    EO.raw_lift sign ⟨p.val + 1, hp⟩ (Fin.snoc (prefixCoefficients ell p) c)
  have hl : (U.raw sign).lift = (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift := by
    rw [U.lift sign, hliftM, hliftO, lift]
  have hval := liftedEvaluation_value_eq (U.raw sign)
    (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) hl hdom hzO input
  rw [← hval]
  simpa only [hcostEq] using U.bound sign z hz hheight hready

/-- **The bound of an upgraded child at a point of another test.** At a point where a test `O` has the input, the
lifts and the reference logarithm of band `p` of the chain's member (as functions near the time), on the selected
fringe above its collar, with the far threshold of the upgrade ready, the raw of the child for `O` is at most the common
constant times `exp (-precision * joinCost)` of `O`. -/
theorem UniformChildUpgrade.value_le_at {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c)
    (hp : p.val + 1 < m) (q : ℕ) (sign : Bool) {R : PacketRequest m n k b} {O : PacketTest F n b R}
    (EO : PacketEvaluation C O) {z : ℂ}
    (input : (P.member q).test.input z = O.input z) (lift : ((P.member q).evaluation ()).lift = EO.lift)
    (refLog : (P.member q).test.path.referenceLog p z.re = O.path.referenceLog p z.re)
    (rate : (P.member q).test.path.rate p z.re = O.path.rate p z.re)
    (hzO : z ∈ EO.domain sign (PacketLabel.child p (prefixCoefficients ell p) c))
    (hz : z ∈ ((U.upgrade q).selected.geometry.room sign p).fringe)
    (hheight : ((U.upgrade q).selected.geometry.room sign p).good z.re +
      ((U.upgrade q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : (U.upgrade q).far.threshold.Ready (P.member q).test.path z.re)
    (hcost : 0 ≤ O.path.joinCost p z.re) :
    ‖(EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z‖ ≤
      U.constant * Real.exp (-U.precision * O.path.joinCost p z.re) := by
  have bound := EarlierChildUpgrade.value_le_at (U.upgrade q) hp sign EO input lift refLog rate hzO hz hheight hready
  have exponent : Real.exp (-(U.upgrade q).precision * O.path.joinCost p z.re) ≤
      Real.exp (-U.precision * O.path.joinCost p z.re) := by
    apply Real.exp_le_exp.mpr
    nlinarith [U.precision_bound q]
  exact bound.trans (mul_le_mul (U.constant_bound q) exponent (Real.exp_pos _).le
    ((U.upgrade q).constant_positive.le.trans (U.constant_bound q)))

end Member

/-- **The chain's member at a certified point.** Along a uniform first-leaf chain on a certified family, at a point
where the certified test of index `q` has the input, the lifts, the rates and the reference logarithms of a test `O`
(the clauses of a certified test), the chain's member at every band has them too. -/
theorem UniformPrefixFamily.member_at_certified {D : PacketData C} {p : Fin m} {ell : Space m}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀} (P : UniformPrefixFamily D p ell) (q : ℕ)
    (same : SamePacketPath (S.family.test q) (P.source.family.test q))
    (lifts : (P.source.evaluation q).lift = (S.evaluation q).lift) {R : PacketRequest m n k b} {O : PacketTest F n b R} (EO : PacketEvaluation C O)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (cert : CertifiedPointClauses O EO.lift (S.family.test q) (S.evaluation q) sign j z) :
    (P.member q).test.input z = O.input z ∧
      ((P.member q).evaluation ()).lift = EO.lift ∧
      (∀ l, (P.member q).test.path.referenceLog l z.re = O.path.referenceLog l z.re) ∧
      (∀ l, (P.member q).test.path.rate l z.re = O.path.rate l z.re) := by
  obtain ⟨hinput, hlift, hrates, hlogs, -⟩ := cert
  have hin : (S.family.test q).input = (P.source.family.test q).input := by
    obtain ⟨hfree, -, -, -, -, hord⟩ := same
    funext w
    simp only [PacketTest.input, hfree, hord]
  have hpath : (P.member q).test.path.referenceLog = (S.family.test q).path.referenceLog := by
    rw [UniformPrefixFamily.member_path]
    exact same.2.1.symm
  refine ⟨?_, ?_, fun l => ?_, fun l => ?_⟩
  · rw [UniformPrefixFamily.member_input, ← hin]
    exact hinput
  · rw [UniformPrefixFamily.member_lift, lifts]
    exact hlift
  · rw [hpath]
    exact hlogs l
  · unfold FreePath.rate
    rw [hpath]
    exact hrates l

theorem UniformFirstLeafChain.member_at_certified {D : PacketData C} {ν : Retest.FlagExponent m}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D ν S)
    (p : Fin m) (q : ℕ) {R : PacketRequest m n k b} {O : PacketTest F n b R} (EO : PacketEvaluation C O)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (cert : CertifiedPointClauses O EO.lift (S.family.test q) (S.evaluation q) sign j z) :
    ((chain.node p).member q).test.input z = O.input z ∧
      (((chain.node p).member q).evaluation ()).lift = EO.lift ∧
      (∀ l, ((chain.node p).member q).test.path.referenceLog l z.re = O.path.referenceLog l z.re) ∧
      (∀ l, ((chain.node p).member q).test.path.rate l z.re = O.path.rate l z.re) :=
  UniformPrefixFamily.member_at_certified (S := S) (chain.node p) q (chain.same_path p q)
    (chain.lifts p q) EO cert

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.absentChild_value_eq_zero
#print axioms Hilbert16.CleanRoom.Cleanup.input_eq_of_heq
#print axioms Hilbert16.CleanRoom.Cleanup.path_eq_of_heq
#print axioms Hilbert16.CleanRoom.Cleanup.UniformPrefixFamily.member_input
#print axioms Hilbert16.CleanRoom.Cleanup.UniformPrefixFamily.member_path
#print axioms Hilbert16.CleanRoom.Cleanup.UniformPrefixFamily.member_lift
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.value_le_at
#print axioms Hilbert16.CleanRoom.Cleanup.UniformFirstLeafChain.member_at_certified

#print axioms Hilbert16.CleanRoom.Cleanup.UniformPrefixFamily.member_at_certified

#print axioms Hilbert16.CleanRoom.Cleanup.EarlierChildUpgrade.value_le_at
