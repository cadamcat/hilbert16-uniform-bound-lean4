import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.Pending.ReadyConj
/-
Zero subtrees: selected paths agree with family paths.

Mathematical names only. Each selected prefix runs on the same request as
the family. Its heterogeneous test identity gives, by congruence, a
heterogeneous path identity; paths share one type, so this is an
equality. Hence member-prefix geometry, determinations and scales
coincide with the family's: the member reduction needs no separate
geometric transport.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Heterogeneous tests over equal requests have equal paths. -/
theorem testPath_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂) :
    t₁.path = t₂.path := by
  cases hreq
  have hpath : HEq t₁.path t₂.path := by
    congr 1
    exact eq_of_heq h
  exact eq_of_heq hpath

#print axioms testPath_eq_of_heq

/-- Selected prefix paths equal the family paths. -/
theorem selectedPath_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) :
    (selection.selected i).test.path = (A.test i).path :=
  testPath_eq_of_heq (selection.request i) (selection.tests i)

#print axioms selectedPath_eq

/-- Selected prefix reference logs equal the family reference logs. -/
theorem selectedReferenceLog_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (j : Fin m) (u : ℝ) :
    (selection.selected i).test.path.referenceLog j u
      = (A.test i).path.referenceLog j u := by
  rw [selectedPath_eq selection i]

#print axioms selectedReferenceLog_eq

/-- Selected prefix scales equal the family scales. -/
theorem selectedScale_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (j : Fin m) (u : ℝ) :
    (selection.selected i).test.path.scale j u
      = (A.test i).path.scale j u := by
  rw [selectedPath_eq selection i]

#print axioms selectedScale_eq

/-- Selected prefix rates equal the family rates. -/
theorem selectedRate_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (j : Fin m) (u : ℝ) :
    (selection.selected i).test.path.rate j u
      = (A.test i).path.rate j u := by
  rw [selectedPath_eq selection i]

#print axioms selectedRate_eq

/-- Isolated child reference logs equal the parent reference logs. -/
theorem isolationReferenceLog_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (j : Fin m) (u : ℝ) :
    I.next.test.path.referenceLog j u = G₀.test.path.referenceLog j u := by
  obtain ⟨_, href, _⟩ := I.same_path
  have h : G₀.test.path.referenceLog j u = I.next.test.path.referenceLog j u := by
    rw [href]
  exact h.symm

#print axioms isolationReferenceLog_eq

/-- Isolated child path scales equal the parent path scales. -/
theorem isolationPath_scale_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (j : Fin m) (u : ℝ) :
    I.next.test.path.scale j u = G₀.test.path.scale j u := by
  have href := isolationReferenceLog_eq I j u
  show Real.exp (I.next.test.path.referenceLog j u)
    = Real.exp (G₀.test.path.referenceLog j u)
  rw [href]

#print axioms isolationPath_scale_eq

/-- Heterogeneous coupled-domain membership over equal requests transports. -/
theorem selectedCoupledDomain_mem_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    {p : Fin m} (sign : Bool) (u : ℝ)
    (hmem : (((u : ℝ)) : ℂ) ∈ coupledDomain t₂.geometry sign p) :
    (((u : ℝ)) : ℂ) ∈ coupledDomain t₁.geometry sign p := by
  cases hreq
  have heq : t₁ = t₂ := eq_of_heq h
  rw [heq]
  exact hmem

#print axioms selectedCoupledDomain_mem_of_heq

/-- Family coupled-domain membership transports to selected prefixes. -/
theorem selectedCoupledDomain_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (sign : Bool) (u : ℝ)
    (hmem : (((u : ℝ)) : ℂ) ∈ coupledDomain (A.test i).geometry sign p) :
    (((u : ℝ)) : ℂ) ∈ coupledDomain (selection.selected i).test.geometry sign p := by
  exact selectedCoupledDomain_mem_of_heq (selection.request i) (selection.tests i)
    sign u hmem

#print axioms selectedCoupledDomain_mem

/-- Heterogeneous ordinary values over equal requests agree. -/
theorem selectedOrdinaryValue_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (z : ℂ) :
    t₁.ordinary.value z = t₂.ordinary.value z := by
  cases hreq
  have heq : t₁ = t₂ := eq_of_heq h
  rw [heq]

#print axioms selectedOrdinaryValue_eq_of_heq

/-- Selected prefix ordinary values equal the family ordinary values. -/
theorem selectedOrdinaryValue_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (i : ι) (z : ℂ) :
    (selection.selected i).test.ordinary.value z
      = (A.test i).ordinary.value z :=
  selectedOrdinaryValue_eq_of_heq (selection.request i) (selection.tests i) z

#print axioms selectedOrdinaryValue_eq

/-- Threshold expressions agree on paths with equal reference logs and equal
anchors. -/
theorem rateExpr_eval_of_sameReferenceLog {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (href : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) (u : ℝ) :
    e.eval P u = e.eval Q u := by
  induction e with
  | constant c => rfl
  | logarithm j =>
      show P.referenceLog j u = Q.referenceLog j u
      exact congrFun (congrFun href j) u
  | scale j =>
      show Real.exp (P.referenceLog j u) = Real.exp (Q.referenceLog j u)
      rw [href]
  | speed j =>
      show deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
      rw [href]
  | add a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | mul a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | inv a ih => simp only [RateExpression.eval, ih]
  | exp a ih => simp only [RateExpression.eval, ih]
  | log a ih => simp only [RateExpression.eval, ih]
  | sinceAnchor =>
      show u - P.anchor = u - Q.anchor
      rw [hanchor]

#print axioms rateExpr_eval_of_sameReferenceLog

/-- Isolated child threshold expressions equal the parent ones. -/
theorem isolationEval_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (e : RateExpression m) (u : ℝ) :
    e.eval I.next.test.path u = e.eval G₀.test.path u :=
  rateExpr_eval_of_sameReferenceLog
    (by obtain ⟨_, href, _⟩ := I.same_path; exact href.symm)
    (by obtain ⟨_, _, _, _, hanc, _⟩ := I.same_path; exact hanc.symm) e u

#print axioms isolationEval_eq

/-- Far-threshold comparison expressions diverge on the isolated child path. -/
theorem childFarComparison_diverges {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp)
    {e : RateExpression m × ℝ} (he : e ∈ I.far.threshold.comparisons) :
    Tendsto (fun u => e.1.eval I.next.test.path u) atTop atTop := by
  obtain ⟨t, ht, heq⟩ := I.far.expressions e he
  rw [heq]
  exact (V.state I.next.history).family.comparisons_diverge () t ht

#print axioms childFarComparison_diverges

/-- Growth-threshold comparison expressions diverge on the isolated child path. -/
theorem childGrowthComparison_diverges {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp)
    (growthNext : CoupledGrowth I.next.coupled)
    {e : RateExpression m × ℝ} (he : e ∈ growthNext.threshold.comparisons) :
    Tendsto (fun u => e.1.eval I.next.test.path u) atTop atTop := by
  obtain ⟨t, ht, heq⟩ := growthNext.threshold_expressions e he
  rw [heq]
  exact (V.state I.next.history).family.comparisons_diverge () t ht

#print axioms childGrowthComparison_diverges

/-- Far-threshold readiness eventually holds on the isolated child path. -/
theorem farReady_eventually {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) :
    ∀ᶠ u in atTop, I.far.threshold.Ready I.next.test.path u :=
  eventually_ready_of_pointwise fun _e he =>
    (childFarComparison_diverges I he).eventually (eventually_ge_atTop _)

#print axioms farReady_eventually

/-- Growth-threshold readiness eventually holds on the isolated child path. -/
theorem growthReady_eventually {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp)
    (growthNext : CoupledGrowth I.next.coupled) :
    ∀ᶠ u in atTop, growthNext.threshold.Ready I.next.test.path u :=
  eventually_ready_of_pointwise fun _e he =>
    (childGrowthComparison_diverges I growthNext he).eventually
      (eventually_ge_atTop _)

#print axioms growthReady_eventually

/-- Tests on the same path inputs share their input function. -/
theorem samePacketPath_input_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  obtain ⟨hfree, _, _, _, _, hord⟩ := h
  funext z
  simp only [PacketTest.input, hfree, hord]

#print axioms samePacketPath_input_eq

/-- Readiness transfers across same-path tests under threshold dominance.

This discharges far-threshold transport onto a new test: every target
comparison is covered by a source comparison with the same expression and
a larger threshold; evaluations agree by the shared reference logarithms. -/
theorem samePathReady_of_thresholdDominance {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (hpath : SamePacketPath T U)
    (H G : RateThreshold m)
    (hdom : ∀ e ∈ G.comparisons,
      ∃ t ∈ H.comparisons, e.1 = t.1 ∧ e.2 ≤ t.2)
    (u : ℝ) (hr : H.Ready T.path u) :
    G.Ready U.path u := by
  obtain ⟨_, href, _, _, hanc, _⟩ := hpath
  intro e he
  obtain ⟨t, ht, heq, hle⟩ := hdom e he
  have hrr := hr t ht
  have hag : t.1.eval U.path u = t.1.eval T.path u :=
    rateExpr_eval_of_sameReferenceLog href.symm hanc.symm t.1 u
  rw [heq, hag]
  exact le_trans hle hrr

#print axioms samePathReady_of_thresholdDominance

/-- Same-path tests are symmetric (all six identities are equations).
Source: 03-separation.tex:1065–1116. -/
theorem samePacketPath_symm {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : SamePacketPath U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm⟩

#print axioms samePacketPath_symm

/-- Old-threshold readiness from new-threshold readiness on same-path tests.

This discharges the `old_ready` (and, per earlier child, the
`earlier_ready`) field shape: the new far threshold's dominance over the
old comparisons pushes its Ready back onto the old test's path.
Source: 03-separation.tex:1065–1116. -/
theorem oldReady_of_samePath {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hpath : SamePacketPath T U)
    (Hnew Hold : RateThreshold m)
    (hdom : ∀ e ∈ Hold.comparisons,
      ∃ t ∈ Hnew.comparisons, e.1 = t.1 ∧ e.2 ≤ t.2) :
    ∀ u, Hnew.Ready U.path u → Hold.Ready T.path u := by
  intro u hu
  exact samePathReady_of_thresholdDominance U T (samePacketPath_symm hpath)
    Hnew Hold hdom u hu

#print axioms oldReady_of_samePath

/-- Reanchoring preserves the packet path.

The reanchor changes the working anchor and restricts the rooms.
All six path identities are reflexive.
Source: 03-separation.tex:1065–1116. -/
theorem reanchor_samePath {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (a : ℝ) (ha : T.workingAnchor ≤ a) :
    SamePacketPath T (T.reanchor a ha) := by
  unfold SamePacketPath
  rw [PacketTest.reanchor_path]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms reanchor_samePath

/-- Reanchoring advances the anchor by construction. -/
theorem reanchor_anchor_le {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (a : ℝ) (ha : T.workingAnchor ≤ a) :
    T.workingAnchor ≤ (T.reanchor a ha).workingAnchor :=
  ha

#print axioms reanchor_anchor_le

/-- Reanchoring keeps the angular geometry restricted to the new forward cut. -/
theorem reanchor_geometry_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (a : ℝ) (ha : T.workingAnchor ≤ a) :
    (T.reanchor a ha).geometry = T.geometry.restrictStart (a - R.backstep) (T.commonStart_le_cut ha) :=
  rfl

#print axioms reanchor_geometry_eq

end Hilbert16.ZeroTargets
