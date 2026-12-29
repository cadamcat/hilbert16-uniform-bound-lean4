import Hilbert16.CleanRoom.Calculus.KeptChildUpgrade
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingValue
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
/-! The selected contour room on the cofinal histories.
Source: 03-separation.tex:91–112,1336–1354; 04-calculus.tex:505–511. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}
  {P : UniformPrefixFamily D p ell} {c : ℝ} {R₀ R₁ : PacketRequest m n k b}
  {S : ControlledHistoryFamily D R₀} {S' : ControlledHistoryFamily D R₁}

open private packetTest_geometry_epsilon_eq_of_heq from Hilbert16.Separation.Pending.UniformTerminalSource

/-- The selected donor's smaller rooms and marked paths give the
logarithms and the angle bound of its transported child. -/
theorem EarlierChildUpgrade.reads_of_donor
    {member : ℕ → SelectedCoupledPrefix D.pathSupply p ell}
    (U : ∀ q, EarlierChildUpgrade (member q) c)
    (paths : ∀ q, SamePacketPath (S.family.test q) (S'.family.test q) ∧
      (S'.evaluation q).lift = (S.evaluation q).lift)
    (rooms : ∀ q sign j, ((S'.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test q).geometry.room sign j).domain) (sign : Bool)
    (donor : ∀ q, (U q).contourHistory = S'.history q)
    (level : ∀ q, p < (U q).contourLevel) :
    (∀ q, ((U q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U q).selected.geometry.room sign p).domain,
        ((U q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
    ∀ q, (U q).selected.geometry.epsilon p ≤ R₁.maximumJoinEpsilon p := by
  constructor
  · intro q
    let T := D.pathSupply.state (U q).contourHistory
    have room_eq : ((T.family.test ()).geometry.room sign p).domain =
        ((S'.family.test q).geometry.room sign p).domain := by
      dsimp [T]
      rw [donor q, room_eq_of_heq (S'.request q) (S'.tests q) sign p]
    have subset : ((U q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain := by
      intro w hw
      apply rooms q sign p
      rw [← room_eq]
      exact (U q).selected.domains sign p hw
    refine ⟨subset, fun l w hw => ?_⟩
    rw [(U q).selected.logarithms sign p]
    obtain ⟨path, lift⟩ := paths q
    have input_eq : (T.family.test ()).input = (S.family.test q).input := by
      have actual : (T.family.test ()).input = (S'.family.test q).input := by
        dsimp [T]
        rw [donor q]
        exact input_eq_of_heq (S'.request q) (S'.tests q)
      rw [actual]
      funext w
      simp only [PacketTest.input, path.1, path.2.2.2.2.2]
    have lift_eq : (T.evaluation ()).lift = (S.evaluation q).lift := by
      dsimp [T]
      rw [donor q, S'.lifts q, lift]
    exact logarithm_eq_of_same_input_lift (S.evaluation q) (T.evaluation ())
      (subset hw) ((U q).selected.domains sign p hw)
      (congrFun input_eq w) lift_eq l
  · intro q
    rw [(U q).selected.inner_epsilon p (level q), donor q,
      packetTest_geometry_epsilon_eq_of_heq (S'.request q) (S'.tests q) p]
    exact (S'.family.test q).join_epsilon_guard p

end Hilbert16.CleanRoom.Cleanup
