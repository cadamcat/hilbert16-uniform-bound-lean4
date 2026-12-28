import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The zero packets inserted at the zero prefixes

The cleanup keeps the raw zero-prefix packets and inserts a zero packet where there is none. A packet whose tree is
pruned at its zero prefixes (`ZeroPrefixPruned`: a zero prefix with a child is reachable) already carries these zero
packets: past the first band whose zero prefix has no child zero, the raw at the zero label vanishes on its domain
(`ZeroPrefixPruned.zeroRaw_vanishes`, from the absent raw one band up), and so do the raws at the children of the zero
prefix of every band whose zero prefix is not reachable (`ZeroPrefixPruned.child_vanishes`). A vanishing raw has
vanishing jets at every lifted point (`germJet_eq_zero_of_vanishes`) and along every evaluation
(`LiftedEvaluation.jet_eq_zero_of_vanishes`). The zero branch at every zero prefix gives a pruned tree
(`zeroPrefixPruned_of_branches`, beside the definition). Source: `04-calculus.tex:494–499,571–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A raw function vanishes when its values vanish on the domain of every representative. -/
def RawVanishes {d : ℕ} (g : LiftedFunction Tag d) : Prop :=
  ∀ r x, x ∈ g.domain r → g.value r x = 0

/-- The zero prefix one band further is reachable when the zero prefix is and has the child zero. -/
theorem reachableRawPrefix_zero_succ {T : PacketTree m n b} {sign : Bool} {d : ℕ} (hd : d < m)
    (h : reachableRawPrefix T sign hd.le (0 : Space d)) (h0 : (0 : ℝ) ∈ T.children sign ⟨d, hd⟩ 0) :
    reachableRawPrefix T sign (Nat.succ_le_of_lt hd) (0 : Space (d + 1)) := by
  intro i
  obtain ⟨i, hi⟩ := i
  rcases Nat.lt_or_ge i d with hlt | hge
  · exact h ⟨i, hlt⟩
  · obtain rfl : i = d := by omega
    exact h0

/-- Jets of functions which agree near a point agree near the point. -/
theorem complexIndependentJet_eventuallyEq_of {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (h : f =ᶠ[𝓝 x] g) (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w f =ᶠ[𝓝 x] complexIndependentJet w g := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    obtain ⟨j, imaginary⟩ := s
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    show fderiv ℝ (complexIndependentJet w f) y _ = fderiv ℝ (complexIndependentJet w g) y _
    rw [hy.fderiv_eq]

/-- The jets of the zero function vanish. -/
theorem complexIndependentJet_zero_fun {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨j, imaginary⟩ := s
    funext x
    show fderiv ℝ (complexIndependentJet w fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [ih, fderiv_const_apply]
    rfl

/-- A function vanishing near a point has vanishing jets there. -/
theorem complexIndependentJet_eq_zero_of_eventually {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (h : f =ᶠ[𝓝 x] fun _ => 0) (w : List (ComplexDerivativeSlot d)) : complexIndependentJet w f x = 0 := by
  rw [(complexIndependentJet_eventuallyEq_of h w).self_of_nhds, complexIndependentJet_zero_fun]

/-- A vanishing raw has vanishing jets at every lifted point. -/
theorem germJet_eq_zero_of_vanishes {d : ℕ} {g : LiftedFunction Tag d} (hg : RawVanishes g) (t : Tag)
    (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) : germJet g t x w = 0 := by
  unfold germJet
  split_ifs with hr
  · refine complexIndependentJet_eq_zero_of_eventually ?_ w
    filter_upwards [(g.domain_open _).mem_nhds hr.some.contains] with y hy using hg _ y hy
  · rfl

/-- A vanishing raw has vanishing jets along every evaluation, on its domain. -/
theorem LiftedEvaluation.jet_eq_zero_of_vanishes {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) (hg : RawVanishes g) {z : ℂ} (hz : z ∈ D)
    (w : List (ComplexDerivativeSlot d)) : E.jet w z = 0 := by
  obtain ⟨W, r, _, hzW, _, hw⟩ := E.locally_represented z hz
  obtain ⟨hin, hjet⟩ := hw z ⟨hzW, hz⟩
  rw [hjet w]
  refine complexIndependentJet_eq_zero_of_eventually ?_ w
  filter_upwards [(g.domain_open r).mem_nhds hin] with y hy using hg r y hy

/-- The zero label is a child of the zero prefix one band up. -/
theorem PacketLabel.child_zero_zero {d : ℕ} (hd : d < m) :
    PacketLabel.child (⟨d, hd⟩ : Fin m) (0 : Space d) 0 = ⟨⟨d + 1, by omega⟩, 0⟩ := by
  unfold PacketLabel.child
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

namespace ZeroPrefixPruned

variable {C : PacketCore Tag F n b}

/-- In a tree pruned at its zero prefixes, the children of a zero prefix which is not reachable are absent, and so their
raws vanish. -/
theorem child_vanishes (pruned : ZeroPrefixPruned C) {sign : Bool} {j : Fin m}
    (unreach : ¬ reachableRawPrefix C.tree sign j.isLt.le (0 : Space j.val)) (a : ℝ) :
    RawVanishes (C.raw sign (PacketLabel.child j 0 a)) :=
  C.absent_raw sign j 0 a fun ha => unreach (pruned sign j a ha)

/-- In a tree pruned at its zero prefixes, the raw at a zero label which is not reachable vanishes: it is the absent
child zero of the zero prefix one band up. -/
theorem zeroRaw_vanishes (pruned : ZeroPrefixPruned C) {sign : Bool} {e : Fin (m + 1)}
    (unreach : ¬ reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val)) :
    RawVanishes (C.raw sign ⟨e, 0⟩) := by
  obtain ⟨e, he⟩ := e
  cases e with
  | zero => exact absurd (reachableRawPrefix_zero C.tree sign _) unreach
  | succ d =>
    have hd : d < m := by omega
    have h0 : (0 : ℝ) ∉ C.tree.children sign ⟨d, hd⟩ 0 :=
      fun h0 => unreach (reachableRawPrefix_zero_succ hd (pruned sign ⟨d, hd⟩ 0 h0) h0)
    have key := C.absent_raw sign ⟨d, hd⟩ 0 0 h0
    rw [PacketLabel.child_zero_zero hd] at key
    exact key

end ZeroPrefixPruned

#print axioms reachableRawPrefix_zero_succ
#print axioms complexIndependentJet_eventuallyEq_of
#print axioms complexIndependentJet_zero_fun
#print axioms complexIndependentJet_eq_zero_of_eventually
#print axioms germJet_eq_zero_of_vanishes
#print axioms LiftedEvaluation.jet_eq_zero_of_vanishes
#print axioms PacketLabel.child_zero_zero
#print axioms ZeroPrefixPruned.child_vanishes
#print axioms ZeroPrefixPruned.zeroRaw_vanishes

end Hilbert16.CleanRoom
