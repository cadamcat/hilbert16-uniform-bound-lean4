import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Entering prefixes of a selected path

A request that continues one selected path adds children of its current
prefix, their collar uses and transitions at that prefix. At every held join
these items restrict to a shorter prefix of the same path, and the request
before the continuation already lists those prefixes.
Source: 03-separation.tex:132–147,1065–1111,1207–1255.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A child of a selected prefix restricts to the shorter selected prefixes. -/
theorem PacketLabel.child_atDepth (ell : Space m) (p q : Fin m) (a : ℝ) {d : ℕ}
    (bound : d ≤ (PacketLabel.child p (prefixCoefficients ell p) a).1.val)
    (depth : d = q.val) (before : q ≤ p) :
    (PacketLabel.child p (prefixCoefficients ell p) a).atDepth d bound =
      ⟨q.castSucc, prefixCoefficients ell q⟩ := by
  subst depth
  change Sigma.mk q.castSucc _ = Sigma.mk q.castSucc _
  congr 1
  funext i
  have earlier : i.val < p.val := i.isLt.trans_le before
  let index : Fin (p.val + 1) := (⟨i.val, earlier⟩ : Fin p.val).castSucc
  change (Fin.snoc (prefixCoefficients ell p) a : Fin (p.val + 1) → ℝ) index =
    ell ⟨i.val, i.isLt.trans q.isLt⟩
  rw [show index = (⟨i.val, earlier⟩ : Fin p.val).castSucc from rfl, Fin.snoc_castSucc]
  rfl

/-- Children of the current prefix, their collar uses and transitions at the
current prefix read the announced prefixes of the selected path.
Source: 03-separation.tex:132–147,1065–1111. -/
theorem HeldEntryPrefixes.of_selectedPath {R Q : PacketRequest m n k b} {ell : Space m} {p : Fin m}
    (announced : ∀ sign (q : Fin m), q ≤ p →
      (sign, (⟨q.castSucc, prefixCoefficients ell q⟩ : PacketLabel m)) ∈ R.labels)
    (labels : ∀ x ∈ Q.labels, x ∉ R.labels →
      ∃ a, x.2 = PacketLabel.child p (prefixCoefficients ell p) a)
    (uses : ∀ u ∈ Q.domainUses, u ∉ R.domainUses →
      u.owner ≤ p ∧ ∃ a, u.label = PacketLabel.child p (prefixCoefficients ell p) a)
    (transitions : ∀ t ∈ Q.transitions, t ∉ R.transitions →
      ∃ sign budget, t = ⟨sign, p, prefixCoefficients ell p, budget⟩) :
    HeldEntryPrefixes R Q := by
  intro j _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨sign, l⟩ listed fresh deeper
    obtain ⟨a, same⟩ := labels _ listed fresh
    dsimp only at same
    subst same
    have before : j.val + 1 ≤ p.val := Nat.lt_succ_iff.mp deeper
    let q : Fin m := ⟨j.val + 1, before.trans_lt p.isLt⟩
    change (sign, (PacketLabel.child p (prefixCoefficients ell p) a).atDepth (j.val + 1) _) ∈ R.labels
    rw [PacketLabel.child_atDepth ell p q a _ rfl before]
    exact announced sign q before
  · rintro ⟨sign, l, node, owner, region⟩ used fresh _ later
    obtain ⟨owned, a, same⟩ := uses _ used fresh
    dsimp only at owned same later
    subst same
    have before : j.val + 1 ≤ p.val := Nat.succ_le_of_lt (later.trans_le owned)
    let q : Fin m := ⟨j.val + 1, before.trans_lt p.isLt⟩
    have depth : min (PacketLabel.child p (prefixCoefficients ell p) a).1.val (j.val + 1) = q.val :=
      min_eq_right (before.trans (Nat.le_succ p.val))
    right
    change (sign, (PacketLabel.child p (prefixCoefficients ell p) a).atDepth
      (min (PacketLabel.child p (prefixCoefficients ell p) a).1.val (j.val + 1)) _) ∈ R.labels
    rw [PacketLabel.child_atDepth ell p q a _ depth before]
    exact announced sign q before
  · intro t used fresh deeper
    obtain ⟨sign, budget, rfl⟩ := transitions t used fresh
    let q : Fin m := ⟨j.val + 1, lt_trans deeper p.isLt⟩
    exact announced sign q (le_of_lt deeper)

/-- A request whose items are all listed before keeps every held demand. -/
theorem HeldDemandsKept.of_items_subset {R Q : PacketRequest m n k b}
    (words : Q.derivatives ⊆ R.derivatives) (labels : Q.labels ⊆ R.labels)
    (uses : ∀ u ∈ Q.domainUses, u ∈ R.domainUses)
    (transitions : ∀ t ∈ Q.transitions, t ∈ R.transitions)
    (normalizations : Q.normalizations ⊆ R.normalizations) : HeldDemandsKept R Q where
  words := WordsKept.of_subset words
  items := ⟨fun _ _ _ mem _ => labels mem, fun _ _ u mem _ => uses u mem,
    fun _ _ _ mem => Or.inl (normalizations mem),
    fun _ _ t mem _ fresh => (fresh (transitions t mem)).elim, fun _ _ t mem _ => transitions t mem⟩
  entries := fun _ _ => ⟨fun _ mem fresh => (fresh (labels mem)).elim,
    fun u mem fresh => (fresh (uses u mem)).elim, fun t mem fresh => (fresh (transitions t mem)).elim⟩

#print axioms PacketLabel.child_atDepth
#print axioms HeldEntryPrefixes.of_selectedPath
#print axioms HeldDemandsKept.of_items_subset

end Hilbert16.Blueprint
