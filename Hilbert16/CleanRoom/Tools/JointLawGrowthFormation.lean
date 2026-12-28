import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
/-! # Finite joint formation from a one-output extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- `carry` and `solve` read a finite list of formulas at once. Their results are joint with each other and with the slots, on
one common cut. Interpreting the formulas one by one does not give this. No positivity of the results is asked. -/
def JointlyFormed {d r : ℕ} (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)
    (f : Fin r → PacketFormula (d + 1) n m k) (Q : Fin r → RealPacketField Tag F n b) : Prop :=
  (∀ i, Stage.wellFormed Y B (f i)) ∧ (∀ i, PacketRestriction (Y 0).core (Q i).core ∧ EqOn (Q i).value ((f i).value Y) (Q i).core.realDomain) ∧
  ∃ (U : Set (Space n)) (W : Set (Space k)) (hY : ∀ i, Inside (Y i).core U W) (hQ : ∀ i, Inside (Q i).core U W),
    (∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a, B.point (s a) ∈ productSet U W) ∧
    Recorded (recut (Y 0).core U W (hY 0))
      (Fin.append (fun i => recut (Y i).core U W (hY i)) (fun i => recut (Q i).core U W (hQ i)))
/-- The joint formation, as a statement: for every finite list at once. -/
def FormsJointly {d : ℕ} (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core) : Prop :=
  Stage.RawReady Y → ∀ (r : ℕ) (f : Fin r → PacketFormula (d + 1) n m k), (∀ i, Stage.wellFormed Y B (f i)) →
    ∃ Q : Fin r → RealPacketField Tag F n b, JointlyFormed Y B f Q

private theorem recut_eq_of_domains (C : PacketCore Tag F n b)
    {U : Set (Space n)} {V : Set (Space k)} (inside : Inside C U V)
    (u : U = C.ordinaryDomain) (v : V = C.freeDomain) : recut C U V inside = C := by
  subst U
  subst V
  exact recut_self C inside

private theorem empty_formation (ready : Stage.RawReady Y) (f : Fin 0 → PacketFormula (d + 1) n m k) :
    JointlyFormed Y B f Fin.elim0 := by
  let C := (Y 0).core
  let U := C.ordinaryDomain
  let V := C.freeDomain
  let v₀ : Space k := fun j => B.point 0 (Fin.natAdd n j)
  have v₀_mem : v₀ ∈ V := ((C.real_domain_product _).mp (B.admissible 0)).2
  have domains := ready.2.2.2
  have inside (i : Fin (d + 1)) : Inside (Y i).core U V :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x hx =>
      (domains i).symm ▸ (C.real_domain_product x).mpr hx⟩
  have membership (i : Fin (d + 1)) (u : Space n) (v : Space k) :
      u ∈ U ∧ v ∈ V ↔ u ∈ (Y i).core.ordinaryDomain ∧ v ∈ (Y i).core.freeDomain := by
    have same : Fin.append u v ∈ C.realDomain ↔ Fin.append u v ∈ (Y i).core.realDomain := by
      rw [domains i]
    simpa only [Fin.append_left, Fin.append_right] using
      (C.real_domain_product (Fin.append u v)).symm.trans
        (same.trans ((Y i).core.real_domain_product (Fin.append u v)))
  have eqCore (i : Fin (d + 1)) : recut (Y i).core U V (inside i) = (Y i).core := by
    have vi : v₀ ∈ (Y i).core.freeDomain :=
      ((membership i b v₀).mp ⟨C.ordinary_contains, v₀_mem⟩).2
    have ordinary : U = (Y i).core.ordinaryDomain := by
      ext u
      exact ⟨fun h => ((membership i u v₀).mp ⟨h, v₀_mem⟩).1,
        fun h => ((membership i u v₀).mpr ⟨h, vi⟩).1⟩
    have free : V = (Y i).core.freeDomain := by
      ext v
      exact ⟨fun h => ((membership i b v).mp ⟨C.ordinary_contains, h⟩).2,
        fun h => ((membership i b v).mpr ⟨(Y i).core.ordinary_contains, h⟩).2⟩
    exact recut_eq_of_domains (Y i).core (inside i) ordinary free
  have emptyInside (i : Fin 0) : Inside (Fin.elim0 i : RealPacketField Tag F n b).core U V :=
    nomatch i
  refine ⟨?_, ?_, U, V, inside, emptyInside,
    ⟨id, strictMono_id, fun a => (C.real_domain_product _).mp (B.admissible a)⟩, ?_⟩
  · intro i
    exact nomatch i
  · intro i
    exact nomatch i
  rw [eqCore 0]
  have empty (i : Fin 0) : recut (Fin.elim0 i : RealPacketField Tag F n b).core U V (emptyInside i) =
      (Fin.elim0 i : PacketCore Tag F n b) := Fin.elim0 i
  rw [funext empty, Fin.append_elim0, funext eqCore]
  exact ready.1

/-- A one-output operation may shrink the common room and pass the retained
prefix together with its new output to the next operation. -/
def FormsOneMore (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) : Prop :=
  ∀ (r : ℕ) (f : Fin (r + 1) → PacketFormula (d + 1) n m k)
    (Q : Fin r → RealPacketField Tag F n b),
    JointlyFormed Y B (fun i => f i.castSucc) Q →
    Stage.wellFormed Y B (f (Fin.last r)) →
    ∃ out : RealPacketField Tag F n b,
      PacketRestriction (Y 0).core out.core ∧ EqOn out.value ((f (Fin.last r)).value Y) out.core.realDomain ∧
      ∃ (U : Set (Space n)) (V : Set (Space k))
        (hY : ∀ i, Inside (Y i).core U V) (hQ : ∀ i, Inside (Q i).core U V) (hout : Inside out.core U V),
        (∃ next : ℕ → ℕ, StrictMono next ∧ ∀ a, B.point (next a) ∈ productSet U V) ∧
        Recorded (recut (Y 0).core U V (hY 0))
          (Fin.snoc (Fin.append (fun i => recut (Y i).core U V (hY i))
            (fun i => recut (Q i).core U V (hQ i))) (recut out.core U V hout))

/-- Finite joint formation follows by passing the entire formed prefix to
the next operation, including its current room and cofinal regime. -/
theorem formsJointly_of_one_more (step : FormsOneMore Y B) : FormsJointly Y B := by
  intro ready r
  induction r with
  | zero =>
    intro f _
    exact ⟨Fin.elim0, empty_formation ready f⟩
  | succ r ih =>
    intro f well
    let f₀ : Fin r → PacketFormula (d + 1) n m k := fun i => f i.castSucc
    obtain ⟨Q, old⟩ := ih f₀ (fun i => well i.castSucc)
    obtain ⟨out, restrict, value, U, V, hY, hQ, hout, cofinal, joint⟩ :=
      step r f Q old (well (Fin.last r))
    let Q' : Fin (r + 1) → RealPacketField Tag F n b := Fin.snoc Q out
    have inside (i : Fin (r + 1)) : Inside (Q' i).core U V := by
      induction i using Fin.lastCases with
      | last => simpa [Q'] using hout
      | cast j => simpa [Q'] using hQ j
    refine ⟨Q', well, ?_, U, V, hY, inside, cofinal, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Q'] using And.intro restrict value
      | cast j => simpa [Q', f₀] using old.2.1 j
    have recuts : (fun i => recut (Q' i).core U V (inside i)) =
        Fin.snoc (fun i => recut (Q i).core U V (hQ i)) (recut out.core U V hout) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        have same : (Q' (Fin.last r)).core = out.core := by simp [Q']
        simpa only [Fin.snoc_last] using recut_congr same (inside (Fin.last r))
      | cast j =>
        have same : (Q' j.castSucc).core = (Q j).core := by simp [Q']
        simpa only [Fin.snoc_castSucc] using recut_congr same (inside j.castSucc)
    rw [recuts, Fin.append_snoc]
    exact joint

#print axioms formsJointly_of_one_more

end Hilbert16.CleanRoom.JointGrowth
