import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.Retest.PrefixSupport
/-! # Reconstructing single-instruction structural changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- The single-instruction changes are the structural operations
which do not begin an independent solve block. -/
private def singleShape : Instruction → Bool
  | .affine .. | .restrict .. => true
  | _ => false

private theorem structural_single_shape {M K : ℕ} (c : Change M K) (h : c.Structural)
    {i : Instruction} (one : c.instructions = [i]) : c.shape.isSome = singleShape i := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one
  all_goals try (subst i; rfl)

private theorem structural_single_no_passive {M K : ℕ} (c : Change M K) (h : c.Structural)
    {q : ℕ} {r : Space q} (one : c.instructions = [.passive r]) : False := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one

private theorem structural_single_no_solve {M K : ℕ} (c : Change M K) (h : c.Structural)
    {l q d : ℕ} {b : Space l} {r : Space q} {idx : Fin q → Fin (d+1)}
    (one : c.instructions = [.solve b r idx]) : False := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one

private theorem structural_affine_shape {M K : ℕ} (c : Change M K) (h : c.Structural)
    {l : ℕ} {b c₀ : Space l} {L : Space l ≃L[ℝ] Space l}
    (one : c.instructions = [.affine b c₀ L]) : c.shape = some (.affine b c₀ L) := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one
  obtain ⟨rfl,hb,hc,hL⟩ := one
  cases hb
  cases hc
  cases hL
  rfl

private theorem structural_restrict_shape {M K : ℕ} (c : Change M K) (h : c.Structural) {l : ℕ}
    (one : c.instructions = [.restrict l]) : c.shape = some (.restrict l) := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one
  subst one
  rfl

/-- In a matched single-instruction structural change the refined
instruction is itself a structural change. Any coordinate change
retains every extra ordinal in the first passive block. -/
theorem Change.replay_single {M K : ℕ} (c : Change M K) (h : c.Structural)
    {i j : Instruction} (one : c.instructions = [i])
    (p : Retention E D) (pass : p.Passive) (pair : p.step i j) :
    ∃ c' : Change D.m D.k, c'.Structural ∧ c'.instructions = [j] ∧
      c.shape.isSome = c'.shape.isSome ∧
      (∀ a < D.n-E.n, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ a, (∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh, c'.shape = some sh → sh.keeps (.ordinary (D.n-E.n+a)) (.ordinary (D.n-E.n+a)) := by
  have shape := structural_single_shape c h one
  have leN : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases pair with ⟨f,rfl,rfl⟩ | ⟨cE,L,cD,L',rfl,rfl,aff⟩ | ⟨q,r,rfl,rfl⟩ |
    ⟨l,l',he,hd,rfl,rfl,last⟩ | ⟨l,l',q,b,b',r,idx,he,hd,rfl,rfl,unknown⟩ |
    ⟨U,W,U',W',rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.store (p.raise f),trivial,rfl,shape,(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
  · refine ⟨.affine D.b cD L',trivial,rfl,shape,?_,?_⟩
    · intro a ha sh hsh
      obtain rfl : sh = .affine D.b cD L' := Option.some.inj hsh.symm
      let j : Fin D.n := ⟨a,ha.trans_le (Nat.sub_le _ _)⟩
      have extra := (pass.ordinary_not_range j).mpr ha
      obtain ⟨base,row⟩ := aff.2.2 j extra
      exact InputPlace.affine_row D.b cD L' base row
    · intro a old sh hsh
      obtain rfl : sh = .affine D.b cD L' := Option.some.inj hsh.symm
      rcases old _ (structural_affine_shape c h one) with ⟨_,bad,_⟩ | ⟨u,v,hu,hv,base,row⟩
      · cases bad
      · have hua : u.val = a := by
          injection hu with e
          exact e.symm
        have hva : v.val = a := by
          injection hv with e
          exact e.symm
        have huv : v = u := Fin.ext (hva.trans hua.symm)
        rw [huv] at base row
        have pos : (p.ordinary u).val = D.n-E.n+a := by rw [pass.1 u,hua]
        rw [← pos]
        apply InputPlace.affine_row D.b cD L'
        · rw [(aff.1 u).1,(aff.1 u).2]
          exact base
        · intro x
          rw [aff.2.1 x u]
          exact DFunLike.congr_fun row (x ∘ p.ordinary)
  · exact (structural_single_no_passive c h one).elim
  · refine ⟨.restrict l',trivial,rfl,shape,?_,?_⟩
    · intro a ha sh hsh
      obtain rfl : sh = .restrict l' := Option.some.inj hsh.symm
      exact ⟨by change a < l'; omega,rfl⟩
    · intro a old sh hsh
      obtain rfl : sh = .restrict l' := Option.some.inj hsh.symm
      obtain ⟨small,_⟩ := old _ (structural_restrict_shape c h one)
      change a < l at small
      exact ⟨by change D.n-E.n+a < l'; omega,rfl⟩
  · exact (structural_single_no_solve c h one).elim
  · exact ⟨.narrow U' W',trivial,rfl,shape,(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
  · exact ⟨.select,trivial,rfl,shape,(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
  · exact ⟨.adjust,trivial,rfl,shape,(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩

#print axioms Change.replay_single

end Hilbert16.CleanRoom
