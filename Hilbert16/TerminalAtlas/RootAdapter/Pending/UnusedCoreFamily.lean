import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Primitive packets which do not use a node

The raw functions of a primitive packet are formulas in the label. At a node
which its exponents do not use, the formula of the zero child is that of the
parent, and at the last node it is a function of the ordinary input on the
ordinary room of the chart. The germ of this function is the terminal
coefficient.
Source: `04-calculus.tex:95–109,1107–1137`, `03-separation.tex:62–76`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request which names one given label. -/
def requestOfLabel (O : OrdinaryRoom n b) (sign : Bool) (α : PacketLabel m) : PacketRequest m n k b where
  labels := {(sign,α)}
  retainedJoins := ∅
  domainUses := []
  minimumSideWeight := 1
  minimumSideWeight_positive := zero_lt_one
  maximumJoinEpsilon := fun _ => 1
  maximumJoinEpsilon_positive := fun _ => zero_lt_one
  derivatives := ∅
  derivatives_sublist := fun _ hw => (Finset.notMem_empty _ hw).elim
  transitions := []
  normalizations := ∅
  jetOrder := 0
  taylorOrder := 0
  backstep := 1
  backstep_positive := one_pos
  angularBufferPowers := []
  safeIntervalLength := 1
  safeIntervalLength_positive := zero_lt_one
  collarWindowConstant := 1
  collarWindowConstant_positive := zero_lt_one
  ordinary := O

/-- One label is named by some request. -/
theorem exists_request_of_label (b : Space n) (sign : Bool) (α : PacketLabel m) :
    ∃ W : PacketRequest m n k b, (sign,α) ∈ W.labels := by
  have inside : ∀ x ∈ closure (Metric.ball (complexify b) 1), dist x (complexify b) ≤ 1 := fun _ hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have compact (r : ℝ) : IsCompact (closure (Metric.ball (complexify b) r)) :=
    (isCompact_closedBall _ r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  exact ⟨requestOfLabel
    { smaller := Metric.ball (complexify b) 1
      larger := Metric.ball (complexify b) 2
      smaller_open := Metric.isOpen_ball
      larger_open := Metric.isOpen_ball
      smaller_convex := convex_ball _ _
      larger_convex := convex_ball _ _
      contains_germ := Metric.mem_ball_self one_pos
      compact_closure := compact 1
      larger_compact_closure := compact 2
      closure_inside := fun x hx => Metric.mem_ball.mpr (by have := inside x hx; linarith)
      slack := 1
      slack_positive := one_pos
      slack_ball := fun x hx z hz => Metric.mem_ball.mpr (by
        have near := inside x hx
        have step := Metric.mem_ball.mp hz
        have triangle := dist_triangle z x (complexify b)
        linarith) } sign α,Finset.mem_singleton_self _⟩

/-- An analytic function on a larger room which agrees near the germ point
with a representative of a coefficient is a representative on that room.
Source: `04-calculus.tex:95–109`. -/
theorem ordinaryCoefficient_on_room {c : ComplexOrdinaryGerm b} (U : OrdinaryCoefficient n b c)
    {O V : Set (ComplexSpace n)} (openO : IsOpen O) (germO : complexify b ∈ O) (openV : IsOpen V)
    (germV : complexify b ∈ V) {f : ComplexSpace n → ℂ} (analytic : AnalyticOnNhd ℂ f O)
    (agree : ∀ w ∈ V, U.value w = f w) :
    ∃ Λ : OrdinaryCoefficient n b c, Λ.domain = O ∧ Λ.value = f := by
  refine ⟨⟨O,openO,germO,f,analytic,?_⟩,rfl,rfl⟩
  refine Eq.trans (Germ.coe_eq.mpr ?_) U.coefficient_germ
  have continuous : Continuous (complexify : Space n → ComplexSpace n) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  filter_upwards [(openV.preimage continuous).eventually_mem germV] with t ht
  exact (agree _ ht).symm

/-- The zero coefficient on the whole space. -/
def zeroOrdinaryCoefficient {c : ComplexOrdinaryGerm b} (zero : c = 0) : OrdinaryCoefficient n b c where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := by subst zero; rfl

variable {O : Set (ComplexSpace n)} {j : Fin m}

theorem UnusedFamily.mono {A : RawCoefficientFamily Tag m n k b} (h : UnusedFamily A O j)
    {O' : Set (ComplexSpace n)} (smaller : O' ⊆ O) : UnusedFamily A O' j where
  absent := h.absent
  missing := fun sign α gone r x hx inside => h.missing sign α gone r x hx (smaller inside)
  child := fun later sign β r s x hr hs inside => h.child later sign β r s x hr hs (smaller inside)
  last := fun final sign α => by
    obtain ⟨Λ,domain,read⟩ := h.last final sign α
    exact ⟨Λ,smaller.trans domain,fun r x hx inside => read r x hx (smaller inside)⟩
  shifted := h.shifted

/-- The raw clauses at every node which the projection does not keep.
Source: `04-calculus.tex:95–109,1107–1137`. -/
def RawUnused {m₀ : ℕ} (node : Fin m₀ ↪o Fin m) (A : RawCoefficientFamily Tag m n k b)
    (O : Set (ComplexSpace n)) : Prop :=
  ∀ j, j ∉ range node → UnusedFamily A O j

theorem RawUnused.mono {m₀ : ℕ} {node : Fin m₀ ↪o Fin m} {A : RawCoefficientFamily Tag m n k b}
    (h : RawUnused node A O) {O' : Set (ComplexSpace n)} (smaller : O' ⊆ O) : RawUnused node A O' :=
  fun j inserted => (h j inserted).mono smaller

/-- The raw clauses of a packet from the formulas of the children which its
tree has. Source: `04-calculus.tex:95–109,1109–1113,1133–1136`. -/
theorem UnusedFamily.of_core (K : PacketCore Tag F n b)
    (missing : ∀ sign (α : Space j.val), (0 : ℝ) ∉ K.tree.children sign j α →
      ∀ r x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → ordinaryProjection x ∈ O →
        (K.raw sign ⟨j.castSucc,α⟩).value r x = 0)
    (child : j.val + 1 < m → ∀ sign (α : Space j.val) c, c ∈ K.tree.children sign j α →
      ∀ r s x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → x ∈ (K.raw sign (PacketLabel.child j α c)).domain s →
        ordinaryProjection x ∈ O → (K.raw sign (PacketLabel.child j α c)).value s x =
          if c = 0 then (K.raw sign ⟨j.castSucc,α⟩).value r x else 0)
    (last : j.val + 1 = m → ∀ sign (α : Space j.val), (0 : ℝ) ∈ K.tree.children sign j α →
      ∃ Λ : OrdinaryCoefficient n b ((K.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j α))),
        O ⊆ Λ.domain ∧ ∀ r x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → ordinaryProjection x ∈ O →
          (K.raw sign ⟨j.castSucc,α⟩).value r x = Λ.value (ordinaryProjection x))
    (shifted : j.val + 1 = m → ∀ sign (ν : Space m), ν j ≠ 0 →
      (K.tree.array sign).coeff (exponentOfCoordinates m ν) = 0) :
    UnusedFamily K.coefficientFamily O j := by
  have label (β : Space (j.val + 1)) : (⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩ : PacketLabel m) =
      PacketLabel.child j (Fin.init β) (β (Fin.last j.val)) := by
    rw [PacketLabel.child,Fin.snoc_init_self]
  have absent (sign : Bool) (β : Space (j.val + 1)) (gone : β (Fin.last j.val) ∉ K.tree.children sign j (Fin.init β)) :
      ∀ s x, x ∈ (K.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).domain s →
        (K.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).value s x = 0 := by
    rw [label]
    exact fun s x hx => K.absent_raw sign j _ _ gone s x hx
  refine ⟨absent,missing,fun later sign β r s x hr hs inside => ?_,fun final sign α => ?_,shifted⟩
  · by_cases known : β (Fin.last j.val) ∈ K.tree.children sign j (Fin.init β)
    · have read := child later sign (Fin.init β) _ known
      rw [← label] at read
      exact read r s x hr hs inside
    · refine (absent sign β known s x hs).trans ?_
      by_cases zero : β (Fin.last j.val) = 0
      · rw [ite_eq_left zero]
        exact (missing sign _ (zero ▸ known) r x hr inside).symm
      · rw [ite_eq_right zero]
  · by_cases zero : (0 : ℝ) ∈ K.tree.children sign j α
    · exact last final sign α zero
    · have gone : (K.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j α)) = 0 := by
        refine K.tree.absent_leaf sign (zeroExtension j α) j ?_
        rw [zeroExtension_at,takePrefix_zeroExtension]
        exact zero
      exact ⟨zeroOrdinaryCoefficient gone,subset_univ _,fun r x hx inside => missing sign α zero r x hx inside⟩

theorem terminalExponent_zero_child (j : Fin m) (α : Space j.val) (final : (PacketLabel.child j α 0).1 = Fin.last m) :
    (PacketLabel.child j α 0).terminalExponent final = zeroExtension j α := by
  funext i
  have depth : j.val + 1 = m := congrArg Fin.val final
  change (Fin.snoc α 0 : Space (j.val + 1)) ⟨i.val,by have := i.isLt; omega⟩ = zeroExtension j α i
  by_cases early : i.val < j.val
  · have index : (⟨i.val,by have := i.isLt; omega⟩ : Fin (j.val + 1)) = (⟨i.val,early⟩ : Fin j.val).castSucc := Fin.ext rfl
    rw [index,Fin.snoc_castSucc]
    simp [zeroExtension,early]
  · have index : (⟨i.val,by have := i.isLt; omega⟩ : Fin (j.val + 1)) = Fin.last j.val :=
      Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [index,Fin.snoc_last]
    simp [zeroExtension,early]

/-- A terminal coefficient which agrees with a chart formula on every plan
room is that formula on the whole ordinary room of the chart.
Source: `04-calculus.tex:95–109,245–277`. -/
theorem exists_leaf_on_room {A : PairedArray m n b} {sign : Bool}
    (U : ∀ ν, OrdinaryCoefficient n b ((A sign).coeff (exponentOfCoordinates m ν)))
    (room : PacketRequest m n k b → Set (ComplexSpace n)) (openRoom : ∀ W, IsOpen (room W))
    (germ : ∀ W, complexify b ∈ room W) {O : Set (ComplexSpace n)} (openO : IsOpen O) (germO : complexify b ∈ O)
    (leaf : Space m → ComplexSpace n → ℂ) (analytic : ∀ ν, AnalyticOnNhd ℂ (leaf ν) O)
    (agree : ∀ W (β : PacketLabel m) (final : β.1 = Fin.last m), (sign,β) ∈ W.labels → ∀ w ∈ room W,
      (U (β.terminalExponent final)).value w = leaf (β.terminalExponent final) w)
    (final : j.val + 1 = m) (α : Space j.val) :
    ∃ Λ : OrdinaryCoefficient n b ((A sign).coeff (exponentOfCoordinates m (zeroExtension j α))),
      Λ.domain = O ∧ Λ.value = leaf (zeroExtension j α) := by
  have last : (PacketLabel.child j α 0).1 = Fin.last m := Fin.ext final
  obtain ⟨W,named⟩ := exists_request_of_label (n := n) (k := k) b sign (PacketLabel.child j α 0)
  have read := agree W _ last named
  rw [terminalExponent_zero_child] at read
  exact ordinaryCoefficient_on_room _ openO germO (openRoom W) (germ W) (analytic _) read

/-- A label is absent when its last exponent is not a child. -/
theorem labelAbsent_child_iff (T : PacketTree m n b) (sign : Bool) (α : Space j.val) (c : ℝ) :
    labelAbsent T sign (PacketLabel.child j α c) ↔ c ∉ T.children sign j α := by
  have read : (PacketLabel.child j α c).2 ⟨j.val,Nat.lt_succ_self _⟩ = c := Fin.snoc_last (α := fun _ => ℝ) c α
  have before : (fun i : Fin j.val => (PacketLabel.child j α c).2 ⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩) = α :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) c α i
  constructor
  · rintro ⟨i,depth,gone⟩
    have same : i = j := Fin.ext (Nat.succ.inj depth)
    subst same
    have gone' : (PacketLabel.child i α c).2 ⟨i.val,Nat.lt_succ_self _⟩ ∉ T.children sign i
        (fun l : Fin i.val => (PacketLabel.child i α c).2 ⟨l.val,l.isLt.trans (Nat.lt_succ_self _)⟩) := gone
    rwa [read,before] at gone'
  · intro gone
    refine ⟨j,rfl,?_⟩
    change (PacketLabel.child j α c).2 ⟨j.val,Nat.lt_succ_self _⟩ ∉ T.children sign j
      (fun l : Fin j.val => (PacketLabel.child j α c).2 ⟨l.val,l.isLt.trans (Nat.lt_succ_self _)⟩)
    rwa [read,before]

/-- The raw clauses of a packet whose exponents vanish at the node.
Source: `03-separation.tex:62–76`, `04-calculus.tex:1107–1137`. -/
theorem UnusedFamily.of_support (K : PacketCore Tag F n b) (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S)
    (tree : K.tree = supportPacketTree A S hS)
    (some : ∀ sign, ∃ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S)
    (unused : ∀ sign (ν : Space m), exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S → ν j = 0)
    (vanishes : ∀ sign (α : Space j.val), 0 < j.val → labelAbsent K.tree sign ⟨j.castSucc,α⟩ →
      ∀ r x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → (K.raw sign ⟨j.castSucc,α⟩).value r x = 0)
    (child : j.val + 1 < m → ∀ sign (α : Space j.val), ¬ labelAbsent K.tree sign (PacketLabel.child j α 0) →
      (0 < j.val → ¬ labelAbsent K.tree sign ⟨j.castSucc,α⟩) →
      ∀ r s x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → x ∈ (K.raw sign (PacketLabel.child j α 0)).domain s →
        ordinaryProjection x ∈ O →
          (K.raw sign (PacketLabel.child j α 0)).value s x = (K.raw sign ⟨j.castSucc,α⟩).value r x)
    (last : j.val + 1 = m → ∀ sign (α : Space j.val), ¬ labelAbsent K.tree sign (PacketLabel.child j α 0) →
      (0 < j.val → ¬ labelAbsent K.tree sign ⟨j.castSucc,α⟩) →
      ∃ Λ : OrdinaryCoefficient n b ((K.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j α))),
        O ⊆ Λ.domain ∧ ∀ r x, x ∈ (K.raw sign ⟨j.castSucc,α⟩).domain r → ordinaryProjection x ∈ O →
          (K.raw sign ⟨j.castSucc,α⟩).value r x = Λ.value (ordinaryProjection x)) :
    UnusedFamily K.coefficientFamily O j := by
  have both (sign : Bool) (α : Space j.val) (positive : 0 < j.val) :
      labelAbsent K.tree sign (PacketLabel.child j α 0) ↔ labelAbsent K.tree sign ⟨j.castSucc,α⟩ := by
    rw [tree]
    exact supportTree_unused_zero_child A S hS sign j positive α (unused sign)
  have present (sign : Bool) (α : Space j.val) (zero : (0 : ℝ) ∈ K.tree.children sign j α) :
      ¬ labelAbsent K.tree sign (PacketLabel.child j α 0) :=
    fun absent => (labelAbsent_child_iff K.tree sign α 0).mp absent zero
  have only (sign : Bool) (α : Space j.val) (c : ℝ) (known : c ∈ K.tree.children sign j α) : c = 0 := by
    rw [tree] at known
    obtain ⟨ν,member,_,read⟩ := known
    exact read.symm.trans (unused sign ν member)
  refine UnusedFamily.of_core K (fun sign α gone r x hx _ => ?_) (fun later sign α c known r s x hr hs inside => ?_)
    (fun final sign α zero => ?_) (fun _ sign ν nonzero => ?_)
  · have positive : 0 < j.val := by
      by_contra root
      refine gone ?_
      rw [tree]
      obtain ⟨ν,member⟩ := some sign
      exact ⟨ν,member,funext fun i => absurd (i.isLt.trans_le (Nat.le_of_not_lt root)) (Nat.not_lt_zero _),
        unused sign ν member⟩
    exact vanishes sign α positive ((both sign α positive).mp ((labelAbsent_child_iff K.tree sign α 0).mpr gone)) r x hx
  · obtain rfl := only sign α c known
    rw [ite_eq_left rfl]
    exact child later sign α (present sign α known)
      (fun positive => fun absent => present sign α known ((both sign α positive).mpr absent)) r s x hr hs inside
  · exact last final sign α (present sign α zero)
      (fun positive => fun absent => present sign α zero ((both sign α positive).mpr absent))
  · refine K.tree.absent_leaf sign ν j fun known => nonzero (only sign _ _ known)

#print axioms ordinaryCoefficient_on_room
#print axioms exists_leaf_on_room
#print axioms UnusedFamily.of_core
#print axioms UnusedFamily.of_support

end Hilbert16.PacketCalculus
