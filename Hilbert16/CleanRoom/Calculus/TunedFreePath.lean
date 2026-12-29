import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
/-! # Free paths with small tunings

A cap keeps a free gap below a fixed multiple of the leading child of the last dependent node. The
construction of the paths takes this multiple small, at most one on the far tail. The free rules
alone record only that it is positive. The entering cost of a capped node is paid by the next scale
because of the small multiple, so the property has its own name.
Source: `02-flags.tex:305–336,793–835`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The free logarithms follow the explicit rules with tunings at most one. As the copy in the Blueprint, the rule asks
no saturated sequence: the far families of `exists_farFamily` run on mixtures which are not saturated.
Source: `02-flags.tex:305–336`. -/
def TunedFreeRules (P : FreePath F) : Prop :=
  ∃ (A : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
    (∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l) ∧ ∀ l, tuning l ≤ 1

/-- The free logarithms follow the explicit rules at every complex argument with small tunings
(`FlagSignature.SmallTuning`), only the free nodes
carry marks, and the column at which the tunings are compared lies before the cut; after the start the free reference
logarithms are at least their values at the column (`ExplicitRulesTo`). That the path is defined at the column is a fact
of its test, not of the rules: each path is constructed over the backstep which its test needs.
Source: `02-flags.tex:286–336,389–392,429–487`; `04-calculus.tex:46–57`. -/
abbrev ExplicitPath (P : FreePath F) (cut : ℝ) : Prop :=
  Hilbert16.Blueprint.ExplicitRulesTo P cut

theorem ExplicitPath.mono {P : FreePath F} {cut cut' : ℝ} (h : ExplicitPath P cut) (later : cut ≤ cut') :
    ExplicitPath P cut' := by
  obtain ⟨S, q, B, tuning, rules, small, marks, low, column⟩ := h
  exact ⟨S, q, B, tuning, rules, small, marks, low, column.trans later⟩

theorem TunedFreeRules.follows {P : FreePath F} (h : TunedFreeRules P) : FollowsFreeRules P := by
  obtain ⟨A, q, B, tuning, rules, _⟩ := h
  exact ⟨A, q, B, tuning, rules⟩

/-- The free rules read the free logarithms, the anchor and the marks of the free nodes. -/
theorem GlobalFreeNodeRule.of_same_free {A : FlagSequence F} {q : ℕ} {P Q : FreePath F} {B : ℝ}
    {tuning : Fin k → ℝ} (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : ∀ l, Q.uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l))
    (real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) {l : Fin k}
    (h : GlobalFreeNodeRule A q P B tuning l) : GlobalFreeNodeRule A q Q B tuning l := by
  have scale (r : Fin k) : Q.scale (F.freeNode r) = P.scale (F.freeNode r) := by
    funext u
    simp only [FreePath.scale, real r]
  simpa only [GlobalFreeNodeRule, free, anchor, marks, scale] using h

theorem TunedFreeRules.of_same_free {P Q : FreePath F} (h : TunedFreeRules P)
    (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : ∀ l, Q.uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l))
    (real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) : TunedFreeRules Q := by
  obtain ⟨A, q, B, tuning, rules, small⟩ := h
  exact ⟨A, q, B, tuning, fun l => GlobalFreeNodeRule.of_same_free free anchor marks real (rules l), small⟩

/-- The marks of the free nodes of a path. -/
def freeMarks (P : FreePath F) (i : Fin m) : Option ℝ := by
  classical
  exact if i ∈ range F.freeNode then P.uncappedAnchor i else none

theorem freeMarks_positive (P : FreePath F) (i : Fin m) (x : ℝ) (h : freeMarks P i = some x) : 0 < x := by
  unfold freeMarks at h
  split at h
  · exact P.uncapped_positive i x h
  · exact absurd h (by simp)

/-- A path with the free logarithms, the anchor and the free marks of a tuned path is tuned. -/
theorem TunedFreeRules.of_freeMarks {P Q : FreePath F} (h : TunedFreeRules P) (free : Q.freeLog = P.freeLog)
    (anchor : Q.anchor = P.anchor) (marks : Q.uncappedAnchor = freeMarks P)
    (real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) : TunedFreeRules Q :=
  h.of_same_free free anchor (fun l => by rw [marks]; simp [freeMarks]) real

end Hilbert16.CleanRoom
