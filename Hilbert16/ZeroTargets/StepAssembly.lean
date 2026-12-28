import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.Basic
import Hilbert16.ZeroTargets.ChildTransport
import Hilbert16.ZeroTargets.ChildZero
import Hilbert16.ZeroTargets.DepthInduction
import Hilbert16.ZeroTargets.DetGap
import Hilbert16.ZeroTargets.GrowthTransfer
import Hilbert16.ZeroTargets.LeftColumns
import Hilbert16.ZeroTargets.MemberValue
import Hilbert16.ZeroTargets.Pending.DecayConvert
import Hilbert16.ZeroTargets.Pending.LinkInputs
import Hilbert16.ZeroTargets.RoomRay
import Hilbert16.ZeroTargets.SelectedTest
import Hilbert16.ZeroTargets.SiblingPass
/-
Zero subtrees: per-sign preliminary bound from isolation.

Mathematical names only. For one fixed sign, the link inputs over a common
start, the tuned ratio input, the transfer-growth-absorption link and the
determination-to-path conversion give arbitrary-order decay of the selected
prefix packet value in family path currency. The sibling pass supplies the
isolation; the two signs combine at the family level. Source:
03-separation.tex:1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Preliminary decay at one sign from isolation and geometric inputs. -/
theorem packetPrelim_of_isolation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (s : Bool)
    {G₀ : SelectedCoupledPrefix V p ell} (hG₀ : G₀ = selection.selected i)
    {c_iso : ℝ} {earlier : EarlierChildrenUpgraded G₀ c_iso} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c_iso earlier hp)
    (growthNext : CoupledGrowth I.next.coupled)
    (h₀ : C.firstBand ≤ p) (h0val : C.firstBand.val = 0)
    {N : ℝ} (hN : 0 < N) (hNa : N * Real.exp 1 < c_iso)
    (hdomG : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain G₀.test.geometry s p)
    (hdomN : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain I.next.test.geometry s (⟨p.val + 1, hp⟩ : Fin m))
    (hrdT : ∀ᶠ u in atTop, I.far.threshold.Ready I.next.test.path u)
    (hrdG : ∀ᶠ u in atTop, growthNext.threshold.Ready I.next.test.path u)
    (hroomC : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (I.next.test.geometry.room s C.firstBand).domain)
    (herrC : ∀ᶠ u in atTop, I.next.test.geometry.error.value u ≤ 1)
    (hroomP : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (G₀.test.geometry.room s C.firstBand).domain)
    (herrP : ∀ᶠ u in atTop, G₀.test.geometry.error.value u ≤ 1) :
    ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖((selection.selected i).coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * (A.test i).path.scale p u) := by
  subst hG₀
  have hpl : p ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    show p.val ≤ p.val + 1
    omega
  have h₁ : C.firstBand ≤ (⟨p.val + 1, hp⟩ : Fin m) := le_trans h₀ hpl
  have hCc : 0 < growthNext.constant := growthNext.constant_positive
  have hE : 0 < Real.exp (growthNext.constant * (I.next.test.path.enteringExceptional
    (⟨p.val + 1, hp⟩ : Fin m))) := Real.exp_pos _
  have hN' : N * Real.exp 1 < c_iso := hNa
  obtain ⟨sq, hqident, hqbound, hqnonneg, hqconv⟩ :=
    linkInputs_of_eventually I growthNext s h₀ h0val
      hdomG hdomN hrdT hrdG hroomC hroomP herrP
  obtain ⟨sr, hrr⟩ := absorbRatio_of_eventually I s
    C.firstBand C.firstBand h₀ h₁ hCc hN' hroomC herrC hroomP herrP
  obtain ⟨M, hM, hlink⟩ := prelimBound_of_transfer I s hN' hE hCc
    (fun u hu => hqident u (le_trans (le_max_left _ _) hu))
    (fun u hu => hqbound u (le_trans (le_max_left _ _) hu))
    (fun u hu => hrr u (le_trans (le_max_right _ _) hu))
    (fun u hu => hqnonneg u (le_trans (le_max_left _ _) hu))
  have hconvFAM : ∀ u : ℝ, max sq sr ≤ u →
      (A.test i).path.scale p u ≤ Real.exp 1
        * (((((selection.selected i).test.geometry.determination s
          C.firstBand).scale p (((u : ℝ)) : ℂ)).re)) := by
    intro u hu
    have h := hqconv u (le_trans (le_max_left _ _) hu)
    rwa [selectedScale_eq selection i p u] at h
  refine ⟨M, max sq sr, hM, fun u hu => ?_⟩
  exact decay_of_detBound hM.le hN.le hlink hconvFAM u hu

#print axioms packetPrelim_of_isolation

/-- Family preliminary decay at one member from isolation. -/
theorem familyPrelim_of_isolation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (B : CoupledProxyFamily G) (i : ι)
    {G₀ : SelectedCoupledPrefix V p ell} (hG₀ : G₀ = selection.selected i)
    {c_iso : ℝ} {earlier : EarlierChildrenUpgraded G₀ c_iso} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c_iso earlier hp)
    (growthNext : CoupledGrowth I.next.coupled)
    (h₀ : C.firstBand ≤ p) (h0val : C.firstBand.val = 0)
    {N : ℝ} (hN : 0 < N) (hNa : N * Real.exp 1 < c_iso)
    (hdomG : ∀ s : Bool, ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain G₀.test.geometry s p)
    (hdomN : ∀ s : Bool, ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain I.next.test.geometry s (⟨p.val + 1, hp⟩ : Fin m))
    (hrdT : ∀ᶠ u in atTop,
      I.far.threshold.Ready I.next.test.path u)
    (hrdG : ∀ᶠ u in atTop,
      growthNext.threshold.Ready I.next.test.path u)
    (hroomC : ∀ s : Bool, ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (I.next.test.geometry.room s C.firstBand).domain)
    (herrC : ∀ᶠ u in atTop,
      I.next.test.geometry.error.value u ≤ 1)
    (hroomP : ∀ s : Bool, ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (G₀.test.geometry.room s C.firstBand).domain)
    (herrP : ∀ᶠ u in atTop,
      G₀.test.geometry.error.value u ≤ 1) :
    ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      (((u : ℝ)) : ℂ) ∈ B.domain i →
      ‖B.value i (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * (A.test i).path.scale p u) := by
  subst hG₀
  obtain ⟨M₀, st₀, hM₀, b₀⟩ := packetPrelim_of_isolation selection i false rfl
    I growthNext h₀ h0val hN hNa (hdomG false) (hdomN false) hrdT
    hrdG (hroomC false) herrC (hroomP false) herrP
  obtain ⟨M₁, st₁, hM₁, b₁⟩ := packetPrelim_of_isolation selection i true rfl
    I growthNext h₀ h0val hN hNa (hdomG true) (hdomN true) hrdT
    hrdG (hroomC true) herrC (hroomP true) herrP
  refine ⟨max M₀ M₁, max st₀ st₁, lt_max_iff.mpr (Or.inl hM₀),
    fun u hu hz => ?_⟩
  obtain ⟨s, hvs⟩ := memberValue_exists_prefixPacket selection B i u hz
  rw [hvs]
  cases s with
  | false =>
      calc ‖((selection.selected i).coupled.packet () false).value
            (((u : ℝ)) : ℂ)‖
          ≤ M₀ * Real.exp (-N * (A.test i).path.scale p u) :=
            b₀ u (le_trans (le_max_left _ _) hu)
        _ ≤ max M₀ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.exp_pos _).le
  | true =>
      calc ‖((selection.selected i).coupled.packet () true).value
            (((u : ℝ)) : ℂ)‖
          ≤ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            b₁ u (le_trans (le_max_right _ _) hu)
        _ ≤ max M₀ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.exp_pos _).le

#print axioms familyPrelim_of_isolation

/-- One sign of preliminary decay in family currency from prefix decay.

The per-sign bound comes from the terminal bridge applied to the
terminal isolation; only the path-scale currency conversion is done here.
Source: 03-separation.tex:1226-1238. -/
theorem packetPrelim_of_terminal {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (s : Bool)
    {G₀ : SelectedCoupledPrefix V p ell} (hG₀ : G₀ = selection.selected i)
    {N : ℝ}
    (bnd : ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖(G₀.coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * G₀.test.path.scale p u)) :
    ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖((selection.selected i).coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * (A.test i).path.scale p u) := by
  subst hG₀
  obtain ⟨M, st, hM, hb⟩ := bnd
  refine ⟨M, st, hM, fun u hu => ?_⟩
  have h := hb u hu
  rwa [selectedScale_eq selection i p u] at h

#print axioms packetPrelim_of_terminal

/-- Family preliminary decay at one member from terminal prefix decay.

This is the terminal-case combiner: the per-sign prefix bounds (discharged
by the terminal bridge from the per-exponent isolation at a > N) lift to
the family proxy through the member-value threading. Source:
03-separation.tex:1226-1238. -/
theorem familyPrelim_of_terminal {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (B : CoupledProxyFamily G) (i : ι)
    {G₀ : SelectedCoupledPrefix V p ell} (hG₀ : G₀ = selection.selected i)
    {N : ℝ}
    (bnd : ∀ s : Bool, ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖(G₀.coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * G₀.test.path.scale p u)) :
    ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      (((u : ℝ)) : ℂ) ∈ B.domain i →
      ‖B.value i (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * (A.test i).path.scale p u) := by
  subst hG₀
  obtain ⟨M₀, st₀, hM₀, b₀⟩ := packetPrelim_of_terminal selection i false rfl (bnd false)
  obtain ⟨M₁, st₁, hM₁, b₁⟩ := packetPrelim_of_terminal selection i true rfl (bnd true)
  refine ⟨max M₀ M₁, max st₀ st₁, lt_max_iff.mpr (Or.inl hM₀),
    fun u hu hz => ?_⟩
  obtain ⟨s, hvs⟩ := memberValue_exists_prefixPacket selection B i u hz
  rw [hvs]
  cases s with
  | false =>
      calc ‖((selection.selected i).coupled.packet () false).value
            (((u : ℝ)) : ℂ)‖
          ≤ M₀ * Real.exp (-N * (A.test i).path.scale p u) :=
            b₀ u (le_trans (le_max_left _ _) hu)
        _ ≤ max M₀ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.exp_pos _).le
  | true =>
      calc ‖((selection.selected i).coupled.packet () true).value
            (((u : ℝ)) : ℂ)‖
          ≤ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            b₁ u (le_trans (le_max_right _ _) hu)
        _ ≤ max M₀ M₁ * Real.exp (-N * (A.test i).path.scale p u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.exp_pos _).le

#print axioms familyPrelim_of_terminal

/-- Depth-induction step from sibling passing and geometric inputs. -/
theorem stepPrelim_of_geometry {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D}
    (isolateAll : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      (ec₂ : EarlierChildrenUpgraded G₂ a₂), ChildIsolation G₂ a₂ ec₂ hp₂)
    (getLData : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      {ec₂ : EarlierChildrenUpgraded G₂ a₂}
      (I₂ : ChildIsolation G₂ a₂ ec₂ hp₂)
      (B₂ : CoupledProxyFamily I₂.next.coupled)
      (gr₂ : CoupledProxyGrowth I₂.next.coupled B₂),
      ArrangedLeftData gr₂)
    (getTData : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      {ec₂ : EarlierChildrenUpgraded G₂ a₂}
      (I₂ : ChildIsolation G₂ a₂ ec₂ hp₂)
      (B₂ : CoupledProxyFamily I₂.next.coupled)
      (upg : PrecedingTransitionUpgrade I₂.next.coupled B₂)
      (zeroC : ZeroSubtree C.tree
        (PacketLabel.child p₂ (prefixCoefficients ell₂ p₂) a₂)),
      ChildUpgradeTransportSource I₂ B₂ upg zeroC)
    (d : ℕ)
    (IH : ∀ (p' : Fin m), m - p'.val = d →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p' ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p' ell'),
      PreliminaryCoupledDecay G' B')
    (p : Fin m) (hd : m - p.val = d + 1) (hp : p.val + 1 < m)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (_Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B := by
  intro i N hN
  set a := N * Real.exp 1 + 1 with ha
  have haNa : N * Real.exp 1 < a := by
    rw [ha]
    exact lt_add_one _
  have earlierC : EarlierChildrenUpgraded (selection.selected i) a :=
    finiteSiblingPass (hp := hp) zero
      (fun c _ ec => isolateAll ec)
      (fun c _ ec I₂ B₂ gr₂ =>
        coupledLeftColumns_of_arranged (getLData I₂ B₂ gr₂) (Nat.succ_pos _))
      (siblingPrelim_of_depthIH d hd hp IH zero)
      (fun c _ ec I₂ B₂ upg => childUpgrade_of_transport I₂ B₂ upg
        (childZero_of_subtreeZero zero c)
        (getTData I₂ B₂ upg (childZero_of_subtreeZero zero c)))
  have Ifin : ChildIsolation (selection.selected i) a _ hp :=
    isolateAll (hp₂ := hp) earlierC
  have growthNext : CoupledGrowth Ifin.next.coupled :=
    childGrowth_of_control Ifin
  have hpl : p ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    show p.val ≤ p.val + 1
    omega
  exact familyPrelim_of_isolation selection B i rfl Ifin growthNext
    (firstBand_le_any p) (C.firstBand_zero) hN haNa
    (fun s => coupledDomain_ray_eventually _ s _ _
      (firstBand_le_any _) C.firstBand_zero)
    (fun s => coupledDomain_ray_eventually _ s _ _
      (le_trans (firstBand_le_any _) hpl) C.firstBand_zero)
    (farReady_eventually Ifin)
    (growthReady_eventually Ifin growthNext)
    (fun s => roomRay_eventually _ s _ C.firstBand_zero)
    (error_le_one_eventually _)
    (fun s => roomRay_eventually _ s _ C.firstBand_zero)
    (error_le_one_eventually _)

#print axioms stepPrelim_of_geometry

/-- Preliminary decay conditional on sibling passing, geometry and terminal inputs. -/
theorem prelimDecay_conditional {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (D : PacketData C) (V : PacketPathSupply C D)
    (isolateAll : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      (ec₂ : EarlierChildrenUpgraded G₂ a₂), ChildIsolation G₂ a₂ ec₂ hp₂)
    (getLData : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      {ec₂ : EarlierChildrenUpgraded G₂ a₂}
      (I₂ : ChildIsolation G₂ a₂ ec₂ hp₂)
      (B₂ : CoupledProxyFamily I₂.next.coupled)
      (gr₂ : CoupledProxyGrowth I₂.next.coupled B₂),
      ArrangedLeftData gr₂)
    (getTData : ∀ {p₂ : Fin m} {ell₂ : Space m}
      {G₂ : SelectedCoupledPrefix V p₂ ell₂} {a₂ : ℝ} {hp₂ : p₂.val + 1 < m}
      {ec₂ : EarlierChildrenUpgraded G₂ a₂}
      (I₂ : ChildIsolation G₂ a₂ ec₂ hp₂)
      (B₂ : CoupledProxyFamily I₂.next.coupled)
      (upg : PrecedingTransitionUpgrade I₂.next.coupled B₂)
      (zeroC : ZeroSubtree C.tree
        (PacketLabel.child p₂ (prefixCoefficients ell₂ p₂) a₂)),
      ChildUpgradeTransportSource I₂ B₂ upg zeroC)
    (terminal : ∀ (p : Fin m), p.val + 1 = m →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p ell'),
      PreliminaryCoupledDecay G' B')
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B := by
  exact preliminary_of_depth terminal
    (fun d IH p hd hp R' ι' A' E' ell' G' sel' Q' B' z' =>
      stepPrelim_of_geometry isolateAll getLData getTData
        d IH p hd hp sel' Q' B' z')
    selection Q B zero

#print axioms prelimDecay_conditional

end Hilbert16.ZeroTargets
