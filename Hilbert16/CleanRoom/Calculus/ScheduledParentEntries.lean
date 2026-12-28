import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledParentLabels
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The announced ancestry of a scalar phase

The successive selections keep every earlier parent, on both
sides. A new child restricts to that parent at a held entrance,
independently of its final exponent.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:141–158,280–304,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData carrier Out growth}
  {R : PacketRequest m n k b} {p j : Fin m} {ell : Space m}

def PhaseParents (R : PacketRequest m n k b) (p : Fin m) (ell : Space m) : Prop :=
  ∀ q : Fin m, q ≤ p → ∀ sign, (sign, (⟨q.castSucc, prefixCoefficients ell q⟩ : PacketLabel m)) ∈ R.labels

theorem ScheduledPrefix.parents {seed parent : P.Answer} (steps : ScheduledPrefix P seed ell p parent) :
    PhaseParents (P.working parent) p ell := by
  induction steps with
  | first root =>
    intro q le sign
    have eq : q = Out.firstBand := Fin.ext (by have := Out.firstBand_zero; omega)
    rw [eq]
    exact (ScheduledPrefix.first root).parentLabels sign
  | @advance p parent hp prev earlier along ih =>
    intro q le sign
    rcases le.eq_or_lt with rfl | lt
    · exact (ScheduledPrefix.advance hp prev earlier along).parentLabels sign
    exact along.extension.1.1 (ih q (Fin.le_def.mpr (Nat.lt_succ_iff.mp lt)) sign)

theorem PhaseParents.child (parents : PhaseParents R p ell) (sign : Bool) (x : ℝ)
    (earlier : j.val + 1 < (PacketLabel.child p (prefixCoefficients ell p) x).1.val) :
    (sign, (PacketLabel.child p (prefixCoefficients ell p) x).enteringPrefix j earlier) ∈ R.labels := by
  have bound : j.val + 1 ≤ p.val := Nat.lt_succ_iff.mp earlier
  let q : Fin m := ⟨j.val + 1, bound.trans_lt p.isLt⟩
  have eq : (PacketLabel.child p (prefixCoefficients ell p) x).enteringPrefix j earlier =
      (⟨q.castSucc, prefixCoefficients ell q⟩ : PacketLabel m) := by
    change Sigma.mk q.castSucc _ = Sigma.mk q.castSucc _
    congr 1
    funext i
    have before : i.val < p.val := i.isLt.trans_le bound
    change (Fin.snoc (prefixCoefficients ell p) x : Fin (p.val + 1) → ℝ) (⟨i.val, before⟩ : Fin p.val).castSucc =
      ell ⟨i.val, i.isLt.trans q.isLt⟩
    rw [Fin.snoc_castSucc]
    rfl
  rw [eq]
  exact parents q bound sign

theorem PhaseParents.collar (parents : PhaseParents R p ell) (sign : Bool) (x : ℝ)
    (earlier : j < p) :
    let l := PacketLabel.child p (prefixCoefficients ell p) x
    (sign, l.atDepth (min l.1.val (j.val + 1)) (min_le_left _ _)) ∈ R.labels := by
  intro l
  have deep : j.val + 1 < l.1.val := Nat.succ_lt_succ earlier
  have adapt (d : ℕ) (hd : d ≤ l.1.val) (eq : d = j.val + 1) :
      l.atDepth d hd = l.enteringPrefix j deep := by
    subst d
    rfl
  rw [adapt _ _ (min_eq_right deep.le)]
  exact parents.child sign x deep

theorem PhaseParents.transition (parents : PhaseParents R p ell) (sign : Bool)
    (earlier : j.val + 1 < p.val) :
    (sign, PacketLabel.enteringPrefix (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)
      j earlier) ∈ R.labels :=
  parents ⟨j.val + 1, earlier.trans p.isLt⟩ earlier.le sign

theorem PhaseParents.steps (parents : PhaseParents R p ell) {t : TransitionRequest m} {a : ℝ}
    (mem : t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, a⟩,
      ⟨false, p, prefixCoefficients ell p, a⟩]) (fresh : t ∉ R.transitions)
    (deep : j.val + 1 < t.band.val) :
    (t.sign, PacketLabel.enteringPrefix (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)
      j deep) ∈ R.labels := by
  have extra := (List.mem_append.mp mem).resolve_left fresh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
  rcases extra with rfl | rfl
  · exact parents.transition true deep
  · exact parents.transition false deep

#print axioms ScheduledPrefix.parents
#print axioms PhaseParents.child
#print axioms PhaseParents.steps

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
