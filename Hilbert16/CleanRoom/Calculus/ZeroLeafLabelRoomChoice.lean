import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary room for the negative labels of a word packet

Choose one first-negative exponent for each reachable negative label read by the finite
derivative calculation. The root and child items of those chains fit in one ordinary
ball, fixed before the initial certified request.
Source: `03-separation.tex:91–98,1065–1116,1211–1256`; `04-calculus.tex:46–60,505–511`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m}

/-- The nonterminal first-negative labels read in the packet of a word. -/
structure ReadNegativeChild (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) where
  sign : Bool
  band : Fin m
  nonterminal : band.val + 1 < m
  coefficients : Space (band.val + 1)
  reachable : reachableRawPrefix (Dc.packet w).tree sign (Nat.succ_le_of_lt band.isLt) coefficients
  negative : FirstNegative coefficients
  read : ∃ d ≤ N, Dc.ReadLabel d coefficients

private theorem finite_readNegativeChild (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) : Finite (ReadNegativeChild Dc N w) := by
  classical
  let L := (wordLabelRequest Dc N w).labels
  let f (α : ReadNegativeChild Dc N w) : {x // x ∈ L} :=
    ⟨(α.sign, ⟨⟨α.band.val + 1, Nat.succ_lt_succ α.band.isLt⟩, α.coefficients⟩),
      by
        obtain ⟨d, hd, read⟩ := α.read
        exact mem_wordLabelRequest Dc hd w α.sign ⟨α.band.val + 1, α.nonterminal⟩
          α.coefficients α.reachable read⟩
  refine Finite.of_injective f ?_
  rintro ⟨s, p, hp, a, ra, na, da⟩ ⟨s', p', hp', a', ra', na', da'⟩ eq
  have he := congrArg Subtype.val eq
  have hs : s = s' := congrArg Prod.fst he
  have hj : p.val + 1 = p'.val + 1 := congrArg (fun x => x.2.1.val) he
  have hp_eq : p = p' := Fin.ext (Nat.succ.inj hj)
  subst s'
  subst p'
  have ha : a = a' := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd he)).2
  subst a'
  rfl

/-- At each of the word's read labels, the selected exponent has the requested prefix,
the label's last coefficient is one of its earlier children, and the same ordinary
room of the initial request fits all these selections. -/
theorem exists_labelExponents_room (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (R : PacketRequest m n k b) :
    ∃ (ν : ReadNegativeChild Dc N w → Retest.FlagExponent m) (L₀ : PacketRequest m n k b),
      R.Refines L₀ ∧ L₀.retainedJoins = R.retainedJoins ∧
      ∀ α : ReadNegativeChild Dc N w,
        (∃ j : Fin m, (∀ i < j, exponentCoordinates m (ν α) i = 0) ∧
          exponentCoordinates m (ν α) j < 0) ∧
        prefixCoefficients (exponentCoordinates m (ν α)) α.band = Fin.init α.coefficients ∧
        α.coefficients (Fin.last α.band.val) ∈ earlierChildSet (Dc.packet w) α.band
          (exponentCoordinates m (ν α)) (exponentCoordinates m (ν α) α.band) ∧
        ∀ R₀ : PacketRequest m n k b, L₀.Refines R₀ →
          ChainRootFitsAt (Dc.packet w) R₀ (ν α) := by
  classical
  let _ : Finite (ReadNegativeChild Dc N w) := finite_readNegativeChild Dc N w
  have existsExponent (α : ReadNegativeChild Dc N w) := exists_exponent_of_firstNegative_label α.negative
  choose ν neg hprefix hlt using existsExponent
  choose radius positive fits using fun α => exists_chainRootFits_room (Dc.packet w) (ν α)
  let center : ComplexSpace n := fun j => (b j : ℂ)
  have hopen : IsOpen (⋂ α, Metric.ball center (radius α)) :=
    isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hmem : center ∈ ⋂ α, Metric.ball center (radius α) :=
    Set.mem_iInter.mpr fun α => Metric.mem_ball_self (positive α)
  obtain ⟨r, hr, hroom⟩ := Metric.isOpen_iff.mp hopen center hmem
  let O := Hilbert16.PacketCalculus.ordinaryRoomCut R.ordinary (r / 4) (by linarith)
  let L₀ := R.withRoom O
  have refines : R.Refines L₀ :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, le_rfl, Set.inter_subset_left, Set.inter_subset_left, fun _ h => h⟩
  have box : closure L₀.ordinary.larger ⊆ Metric.closedBall center (r / 2) := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change O.larger ⊆ Metric.ball center (r / 2)
    have hball : O.larger ⊆ Metric.ball center (2 * (r / 4)) := Set.inter_subset_right
    simpa only [show 2 * (r / 4) = r / 2 by ring] using hball
  refine ⟨ν, L₀, refines, rfl, fun α => ⟨neg α, hprefix α, ?_, ?_⟩⟩
  · have reachable : reachableRawPrefix (Dc.packet w).tree α.sign (Nat.succ_le_of_lt α.band.isLt)
        (Fin.snoc (Fin.init α.coefficients) (α.coefficients (Fin.last α.band.val))) := by
      rw [Fin.snoc_init_self]
      exact α.reachable
    have memChild := ((reachableRawPrefix_snoc_iff (Dc.packet w).tree α.sign α.band
      (Fin.init α.coefficients) (α.coefficients (Fin.last α.band.val)) _).mp reachable).2
    refine ⟨?_, hlt α⟩
    rw [hprefix α]
    cases hs : α.sign
    · exact Or.inr (by simpa only [hs] using memChild)
    · exact Or.inl (by simpa only [hs] using memChild)
  · intro R₀ hR₀
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, smaller, -⟩ := hR₀
    exact fits α R₀ ((closure_mono smaller).trans (box.trans
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans
        (hroom.trans ((Set.iInter_subset _ α).trans Metric.ball_subset_closedBall)))))

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_labelExponents_room
