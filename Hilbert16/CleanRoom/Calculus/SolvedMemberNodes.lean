import Hilbert16.CleanRoom.Calculus.SolvedMemberBands
/-! # The nodes of all bands of one member, fixed before its items

The nodes of a member are those of each of its atlases (its own and those of its backgrounds), of each sign and of each band, with the
given isomorphism on the inner bands and the limit Jacobian on the last band. Before the items every old item fixes, at each node, a
budget of its transition and further old items, and every node fixes some old items of its own. Then for finitely many old items and
finitely many demands at them, the node of every band pays the demands on far enough sheets, when the old items of the member contain
these items with their further ones and the steps which the node reads are read.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The nodes of one member: an atlas, a sign and a band. -/
abbrev MemberNode (m : ℕ) := Option (Fin m) × Bool × Fin m

variable (P) in
/-- The isomorphism at the node of a band: the given one on the inner bands, the limit Jacobian on the last band. -/
def nodeJacobian (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (j : Fin m) : ComplexSpace q ≃L[ℝ] ComplexSpace q :=
  if j.val + 1 < m then J else limitJacobian P

theorem nodeJacobian_inner {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {j : Fin m} (h : j.val + 1 < m) : nodeJacobian P J j = J :=
  if_pos h

theorem nodeJacobian_last {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {j : Fin m} (h : j.val + 1 = m) :
    nodeJacobian P J j = limitJacobian P :=
  if_neg (by omega)

/-- The budgets and extra items come from the formal nodes before
the sheet service or any testing family is chosen. -/
def memberNodeSource (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    {c₀ gain : ℝ} {p : MemberNode m → ℝ} (c0 : 0 < c₀) (gain0 : 0 < gain) (lt : ∀ i, gain < p i) (p1 : ∀ i, p i ≤ 1)
    (least : ∀ (i : MemberNode m) r, ∀ a ∈ kids (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1)
      i.2.1 i.2.2 (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a) :=
  exists_item_nodes (G := G) (contextSymbols S)
    (fun i : MemberNode m => SheetService.memberAtlas C i.1) (fun i => SheetService.memberClean clean i.1)
    (fun i => nodeJacobian P J i.2.2) (fun i => i.2.1) (fun i => i.2.2) c0 gain0 lt p1 least

/-- All additional raw items at a signed band of the member. A
transition reads every relevant atlas at its own band. The fixed
join demands use the union over all signed bands.
Source: `03-separation.tex:132–147`, `04-calculus.tex:1010–1075`. -/
def memberNodeExtras (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (extra : MemberNode m → OldItem m q → Finset (OldItem m q)) (extra₀ : MemberNode m → Finset (OldItem m q))
    (owner : Bool × Fin m) (T : Finset (OldItem m q)) : Finset (OldItem m q) := by
  classical
  exact Finset.univ.biUnion fun σ : Option (Fin m) =>
    let i : MemberNode m := (σ, owner)
    extra₀ i ∪ T.biUnion (extra i) ∪
    (equationKids S (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) i.2.1 i.2.2).image
      fun y => OldItem.raw y.1 y.2

namespace SheetService

variable {v : ℕ} {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)} {c : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ} {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {β : MemberNode m → OldItem m q → ℝ} {extras : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q)} {gain c₀ : ℝ}
  {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {K : ℝ}
  {W : Fin v → PacketRequest m (n + q) k (Fin.append b u)} {x : Fin v} {equation : Fin q → Fin v}
  {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}

end SheetService

end Hilbert16.CleanRoom.Series
