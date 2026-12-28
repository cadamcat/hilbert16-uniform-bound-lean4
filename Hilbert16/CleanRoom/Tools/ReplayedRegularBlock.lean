import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSwap
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
/-! # The replayed regular center block

A replay whose added ordinary inputs form one passive block in front
turns the center block of a projected chart into the center block of the
replaying chart. The store of the center sum and the store of the
derivative read the last stored slot and the last ordinary input, the
passive insertion and the interchange are those of the larger chart, and
the regular equation and its solve read the fresh coordinate and the last
stored slot. The new names of the block are the next new names of the
replaying chart, which places the slots read by the equation and the solve.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269,710–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.PackageProofs.OrdinaryPromotion (extendScaleCoefficient)

namespace PacketFormula

variable {count count' n n' m m' k k' : ℕ}

theorem map_pow_any (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k')
    (ρ : Space m → Space m') (g : PacketFormula count n m k) :
    ∀ j : ℕ, (g.pow j).map τ σ τF ρ = (g.map τ σ τF ρ).pow j
  | 0 => rfl
  | j + 1 => by
    simp only [pow, map]
    rw [map_pow_any τ σ τF ρ g j]

theorem map_iterate_deriv_any (τ : Fin count → Fin count') (σ : Fin n → Fin n')
    (τF : Fin k → Fin k') (ρ : Space m → Space m') (w : Fin n) (f : PacketFormula count n m k) :
    ∀ j : ℕ, ((deriv w)^[j] f).map τ σ τF ρ = (deriv (σ w))^[j] (f.map τ σ τF ρ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [map]
    rw [map_iterate_deriv_any τ σ τF ρ w f j]

theorem map_centerSum_any (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k')
    (ρ : Space m → Space m') (f : PacketFormula count n m k) (z : Fin n) (p l : ℕ) :
    ∀ q : ℕ, (f.centerSum z p l q).map τ σ τF ρ = (f.map τ σ τF ρ).centerSum (σ z) p l q
  | 0 => rfl
  | q + 1 => by
    simp only [centerSum, map]
    rw [map_centerSum_any τ σ τF ρ f z p l q, map_pow_any, map_iterate_deriv_any]

end PacketFormula

/-- Two stores of iterated derivatives of one base slot agree when their
counts, slots and directions agree. -/
theorem Instruction.absorb_derivative_congr {c c' N N' M M' K K' q : ℕ} (hc : c = c') (hn : N = N')
    (hm : M = M') (hk : K = K') (w : Fin N) (w' : Fin N') (hw : w.val = w'.val)
    (i : Fin c) (i' : Fin c') (hi : i.val = i'.val) :
    Instruction.absorb ((PacketFormula.deriv w)^[q] (.base i) : PacketFormula c N M K) =
      Instruction.absorb ((PacketFormula.deriv w')^[q] (.base i') : PacketFormula c' N' M' K') := by
  subst hc hn hm hk
  obtain rfl : w = w' := Fin.ext hw
  obtain rfl : i = i' := Fin.ext hi
  rfl

private theorem shifted_base_any {e n : ℕ} (σ : Fin n ↪ Fin (e+n))
    (x : Space n) (y : Space (e+n)) (shift : ∀ i, (σ i).val = e+i.val)
    (base : ∀ i, y (σ i) = x i) (extra : ∀ i, i ∉ range σ → y i = 0) :
    y = Fin.append (0 : Space e) x := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    apply extra
    rintro ⟨l,hl⟩
    have eq := congrArg Fin.val hl
    simp only [Fin.val_castAdd,shift] at eq
    omega
  | right i =>
    rw [Fin.append_right]
    have eq : σ i = Fin.natAdd e i := Fin.ext (shift i)
    rw [← eq,base]

private theorem append_one_assoc_any {e n : ℕ} (a : Space e) (b : Space n) (c : Space 1) :
    Fin.append (Fin.append a b) c = Fin.append a (Fin.append b c) := by
  simpa only [Fin.cast_refl,Function.comp_id] using Fin.append_assoc a b c

private def Instruction.solveBase (i : Instruction) (n : ℕ) (b : Space n) : Prop :=
  match i with
  | .solve c r _ => HEq b (Fin.append c r)
  | _ => True

private theorem Move.solveBase {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction.solveBase n b := by
  cases M <;> trivial

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem ActualStep.solveBase {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    i.solveBase U.n U.b := by
  cases h
  case move => exact Move.solveBase _
  all_goals trivial

/-- A store keeps the ordinary inputs and the origin. -/
theorem ActualStep.absorb_shape {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    {c N M K : ℕ} {f : PacketFormula c N M K} (hi : i = .absorb f) : V.n = U.n ∧ HEq V.b U.b := by
  cases h with
  | absorb => exact ⟨rfl,HEq.rfl⟩
  | move U M _ _ => exact False.elim (M.instruction_ne_store f hi)
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

private theorem affine_retype {J : Endpoint source} {N : ℕ} (b₀ c₀ : Space N) (L₀ : Space N ≃L[ℝ] Space N)
    (hN : N = J.n) (hb : HEq b₀ J.b) :
    ∃ (c : Space J.n) (L : Space J.n ≃L[ℝ] Space J.n), Instruction.affine b₀ c₀ L₀ = .affine J.b c L := by
  subst hN
  obtain rfl := eq_of_heq hb
  exact ⟨c₀,L₀,rfl⟩

/-- A store keeps the ordinary inputs. -/
theorem ActualStep.ordinary_absorb {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hi : i = .absorb f) : V.n = U.n := by
  cases h with
  | absorb => rfl
  | move U M _ _ => exact False.elim (M.instruction_ne_store f hi)
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

/-- An affine move keeps the number of ordinary inputs. -/
theorem Move.dim_of_affine {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) {N : ℕ}
    {b' c' : Space N} {L : Space N ≃L[ℝ] Space N} (hi : M.instruction = .affine b' c' L) : l = n := by
  cases M with
  | affine => rfl
  | passive => cases hi
  | «section» => cases hi

/-- An affine move keeps the ordinary inputs. -/
theorem ActualStep.ordinary_affine {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    {N : ℕ} {b c : Space N} {L : Space N ≃L[ℝ] Space N} (hi : i = .affine b c L) : V.n = U.n := by
  cases h with
  | absorb => cases hi
  | move U M _ _ => exact Move.dim_of_affine M hi
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

namespace Retention

variable {E D : Endpoint source} {p : Retention E D}

/-- A replayed store is the raised store, read in the types of the old
formula. -/
theorem step_absorb_map {c N M K : ℕ} {f : PacketFormula c N M K} {j : Instruction}
    (h : p.step (.absorb f) j) :
    ∃ (hc : c = E.d+1) (hn : N = E.n) (hm : M = E.m) (hk : K = E.k),
      j = .absorb (f.map (p.slot ∘ Fin.cast hc) (p.ordinary ∘ Fin.cast hn) (p.free ∘ Fin.cast hk)
        (extendScaleCoefficient p.node ∘ fun γ => γ ∘ Fin.cast hm.symm)) := by
  rcases h with ⟨f₀,old,rfl⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hc,hn,hm,hk,hf⟩ := Instruction.absorb.inj old
  subst hc hn hm hk
  obtain rfl := eq_of_heq hf
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A replayed passive insertion inserts the same point. -/
theorem step_passive_same {q : ℕ} {r : Space q} {j : Instruction} (h : p.step (.passive r) j) :
    j = .passive r := by
  rcases h with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨q',r',old,rfl⟩ | ⟨_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hq,hr⟩ := Instruction.passive.inj old
  subst hq
  obtain rfl := eq_of_heq hr
  rfl

/-- The replayed interchange has the same two final coordinates and fixes
the first passive block. -/
theorem step_regular_affine (pass : p.Passive) {e N : ℕ} (size : D.n - E.n = e) (b : Space N)
    (z w : Space 1) {j : Instruction}
    (h : p.step (.affine (Fin.append (Fin.append b z) w)
      (Fin.append (Fin.append b w) z) (Replacement.swap N)) j) :
    j = .affine (Fin.append (Fin.append (Fin.append (0 : Space e) b) z) w)
      (Fin.append (Fin.append (Fin.append (0 : Space e) b) w) z) (Replacement.swap (e+N)) := by
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases h with ⟨_,bad,_⟩ | ⟨c,L,c',L',old,new,ret⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hn,hb,hc,hL⟩ := Instruction.affine.inj old
  rcases E with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases D with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change N+2 = NU at hn
  change NU ≤ NV at le
  change NV-NU = e at size
  have hN : NV = (e+N)+2 := by omega
  subst NU
  subst NV
  have eq : Fin.append (Fin.append b z) w = bU := eq_of_heq hb
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (Fin.append (Fin.append (0 : Space e) b) z) w := by
    have read : bV = Fin.append (0 : Space e) bU :=
      shifted_base_any p.ordinary bU bV shift p.base pass.2
    rw [read,← eq,← append_one_assoc_any (0 : Space e) (Fin.append b z) w,
      ← append_one_assoc_any (0 : Space e) b z]
  have ceq : Fin.append (Fin.append b w) z = c := eq_of_heq hc
  have Leq : Replacement.swap N = L := eq_of_heq hL
  let oldBase : Space (N+1+1) := Fin.append (m := N+1) (n := 1) (Fin.append b z) w
  let oldTarget : Space (N+1+1) := Fin.append (m := N+1) (n := 1) (Fin.append b w) z
  let newBase : Space (e+N+1+1) :=
    Fin.append (m := e+N+1) (n := 1)
      (Fin.append (m := e+N) (n := 1) (Fin.append (0 : Space e) b) z) w
  have eq₀ : oldBase = bU := eq
  have eq₁ : oldTarget = c := ceq
  have eq₂ : newBase = bV := base.symm
  have ret' : RetainedAffine p.ordinary oldBase oldTarget
      (Replacement.swap N) newBase c' L' := by
    change RetainedAffine p.ordinary bU c L bV c' L' at ret
    simpa only [eq₀,eq₁,Leq,eq₂] using ret
  obtain ⟨hc',hL'⟩ := RetainedAffine.exchange
    (b' := Fin.append (0 : Space e) b) shift (by omega) ret'
  change j = .affine bV c' L' at new
  rw [base,hc',hL'] at new
  exact new

/-- The replayed regular equation compares the fresh coordinate with the
slot to which the replay sends the old operand slot. -/
theorem step_regular_equation (pass : p.Passive) {e d d' N M K m' k' : ℕ} (size : D.n - E.n = e)
    (hm : D.m = M) (hk : D.k = K) (count : D.d = d')
    (slot : ∀ x : Fin (E.d+1), x.val = d → (p.slot x).val = d')
    {j : Instruction} (h : p.step (.absorb (Replacement.regularEquation d N m' k')) j) :
    j = .absorb (Replacement.regularEquation d' (e+N) M K) := by
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases h with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases E with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases D with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d+1 = dU+1 at hd
  change N+2 = NU at hn
  change m' = MU at hM
  change k' = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  change dV = d' at count
  have ord : NV = (e+N)+2 := by omega
  have cnt : dU = d := by omega
  subst NU MU KU MV KV NV dU dV
  have feq := eq_of_heq hf
  subst f
  have slot' : p.slot (Fin.last d) = Fin.last d' := Fin.ext (slot _ rfl)
  have fresh : p.ordinary (Replacement.fresh N) = Replacement.fresh (e+N) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Replacement.fresh,Fin.val_castSucc,Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,Replacement.regularEquation,PacketFormula.diff,PacketFormula.map,slot',fresh]

/-- The replayed solve of the last coordinate keeps its origin behind the
passive block and selects the slot to which the replay sends the old
equation slot. -/
theorem step_last_solve (pass : p.Passive) {E' D' : Endpoint source} {e d d' N : ℕ}
    (size : D.n - E.n = e) (count : D.d = d'+1)
    (slot : ∀ x : Fin (E.d+1), x.val = d+1 → (p.slot x).val = d'+1)
    (b : Space N) (z : Space 1) {j : Instruction}
    (actual : ActualStep E E' (.solve b z (fun _ => Fin.last (d+1)))) (actual' : ActualStep D D' j)
    (h : p.step (.solve b z (fun _ => Fin.last (d+1))) j) :
    j = .solve (Fin.append (0 : Space e) b) z (fun _ => Fin.last (d'+1)) := by
  have oldBase := actual.solveBase
  have newBase := actual'.solveBase
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases h with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨l,l',q,c,c',r,idx,hu,hv,old,new,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,hq,hd,hc,hr,hi⟩ := Instruction.solve.inj old
  subst l q
  have re := eq_of_heq hr
  subst r
  have ce := eq_of_heq hc
  subst c
  rw [new] at newBase
  rcases E with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases D with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change NU = N+1 at hu
  change NV = l'+1 at hv
  change NV-NU = e at size
  change NU ≤ NV at le
  have lEq : l' = e+N := by omega
  change d+1 = dU at hd
  change dV = d'+1 at count
  subst l' NU NV dU dV
  have idxeq := eq_of_heq hi
  subst idx
  change HEq bU (Fin.append b z) at oldBase
  change HEq bV (Fin.append c' z) at newBase
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (0 : Space e) bU :=
    shifted_base_any p.ordinary bU bV shift p.base pass.2
  have oldEq : bU = Fin.append b z := eq_of_heq oldBase
  have newEq : bV = Fin.append c' z := eq_of_heq newBase
  have full : Fin.append c' z = Fin.append (Fin.append (0 : Space e) b) z := by
    rw [← newEq,base,oldEq,← append_one_assoc_any (0 : Space e) b z]
  have eq : c' = Fin.append (0 : Space e) b := by
    funext i
    have read := congrFun full (Fin.castAdd 1 i)
    simpa only [Fin.append_left] using read
  rw [new]
  change Instruction.solve c' z (p.slot ∘ (fun _ => Fin.last (d+1))) = _
  have slot' : p.slot (Fin.last (d+1)) = Fin.last (d'+1) := Fin.ext (slot _ rfl)
  rw [eq]
  simp only [Function.comp_def, slot']

end Retention

namespace Retention.Trace

/-- The first replayed operation of a continuation which does not begin
with a restriction. -/
theorem cons_inv {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {i : Instruction} {is js : List Instruction} (h : p.Trace r (i :: is) js)
    (hi : ∀ l, i ≠ .restrict l) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (j : Instruction) (js' : List Instruction),
      js = j :: js' ∧ ActualStep E E₁ i ∧ p.Passive ∧ p.StepRecord q i j ∧ q.Trace r is js' := by
  cases h with
  | cons actual passive record rest => exact ⟨_,_,_,_,_,rfl,actual,passive,record,rest⟩
  | selected actual passive same passive' slots maps rest => exact (hi _ rfl).elim

/-- An empty continuation is replayed by the empty one. -/
theorem nil_inv {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {js : List Instruction} (h : p.Trace r [] js) : js = [] := by
  cases h
  rfl

/-- An empty continuation ends at the comparison it starts from. -/
theorem nil_inv_eq {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {js : List Instruction} (h : p.Trace r [] js) : js = [] ∧ E = E' ∧ D = D' ∧ HEq p r := by
  cases h
  exact ⟨rfl,rfl,rfl,HEq.rfl⟩

set_option maxHeartbeats 4000000 in
/-- A replay of the center block of a projected chart, whose comparison
sends the last slot of the projected chart to the last slot of the replaying
chart, is the center block of the replaying chart, behind its passive block. -/
theorem regular_center_block {U V E' D' : Endpoint source} {q : Retention U V} {r : Retention E' D'}
    (pass : q.Passive) {Y : Endpoint source} {p l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) {js : List Instruction}
    (trace : q.Trace r ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) js)
    (slotLast : ∀ x : Fin (U.d+1), x.val = Y.d → (q.slot x).val = V.d) :
    ∃ (a' : ℕ) (_ : V.n = a'+1) (z' : Fin V.n) (_ : z'.val+1 = V.n) (b' : Space a'),
      js = [.absorb ((PacketFormula.base (Fin.last V.d) :
          PacketFormula (V.d+1) V.n V.m V.k).centerSum z' p l (p-1))] ++
        Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[p-1]
          (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)) := by
  simp only [Replacement.regular, Replacement.withFresh, List.singleton_append] at trace
  obtain ⟨E₁,D₁,q₁,j₀,js₁,rfl,act₀,_,rec₀,tr₁⟩ := trace.cons_inv (fun _ h => by cases h)
  obtain ⟨E₂,D₂,q₂,j₁,js₂,rfl,act₁,_,rec₁,tr₂⟩ := tr₁.cons_inv (fun _ h => by cases h)
  obtain ⟨E₃,D₃,q₃,j₂,js₃,rfl,act₂,_,rec₂,tr₃⟩ := tr₂.cons_inv (fun _ h => by cases h)
  obtain ⟨E₄,D₄,q₄,j₃,js₄,rfl,act₃,_,rec₃,tr₄⟩ := tr₃.cons_inv (fun _ h => by cases h)
  obtain ⟨E₅,D₅,q₅,j₄,js₅,rfl,act₄,_,rec₄,tr₅⟩ := tr₄.cons_inv (fun _ h => by cases h)
  obtain ⟨E₆,D₆,q₆,j₅,js₆,rfl,act₅,_,rec₅,tr₆⟩ := tr₅.cons_inv (fun _ h => by cases h)
  obtain rfl := tr₆.nil_inv
  obtain ⟨e,he⟩ : ∃ e, V.n - U.n = e := ⟨_,rfl⟩
  have size₁ : D₁.n - E₁.n = e := rec₀.2.2.1.2.2.2.symm.trans he
  have size₂ : D₂.n - E₂.n = e := rec₁.2.2.1.2.2.2.symm.trans size₁
  have size₃ : D₃.n - E₃.n = e := rec₂.2.2.1.2.2.2.symm.trans size₂
  have size₄ : D₄.n - E₄.n = e := rec₃.2.2.1.2.2.2.symm.trans size₃
  have size₅ : D₅.n - E₅.n = e := rec₄.2.2.1.2.2.2.symm.trans size₄
  have pass₁ : q₁.Passive := rec₀.2.2.2.1
  have pass₂ : q₂.Passive := rec₁.2.2.2.1
  have pass₃ : q₃.Passive := rec₂.2.2.2.1
  have pass₄ : q₄.Passive := rec₃.2.2.2.1
  have pass₅ : q₅.Passive := rec₄.2.2.2.1
  -- the store of the center sum
  obtain ⟨hc₀,hn₀,hm₀,hk₀,hj₀⟩ := Retention.step_absorb_map rec₀.1
  have le₀ : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have dimV : V.n = (e+a)+1 := by omega
  have zval : (q.ordinary (Fin.cast hn₀ z)).val = e+a := by
    rw [pass.1]
    simp only [Fin.val_cast]
    omega
  have slot₀ : q.slot (Fin.cast hc₀ (Fin.last Y.d)) = Fin.last V.d := Fin.ext (slotLast _ rfl)
  have hj₀' : j₀ = .absorb ((PacketFormula.base (Fin.last V.d) :
      PacketFormula (V.d+1) V.n V.m V.k).centerSum (q.ordinary (Fin.cast hn₀ z)) p l (p-1)) := by
    rw [hj₀,PacketFormula.map_centerSum_any]
    simp only [PacketFormula.map,Function.comp_apply,slot₀]
  have dD₁ : D₁.d = V.d+1 := rec₀.2.1.names_absorb hj₀'
  have dE₁ : E₁.d = U.d+1 := act₀.names_absorb rfl
  -- the store of the derivative
  obtain ⟨hc₁,hn₁,hm₁,hk₁,hj₁⟩ := Retention.step_absorb_map rec₁.1
  have le₁ : E₁.n ≤ D₁.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q₁.ordinary
  obtain ⟨y₁,hy₁,hs₁⟩ := rec₀.2.2.2.2.1 ⟨Y.d,by omega⟩
  have slot₁ : (q₁.slot (Fin.cast hc₁ (Fin.last Y.d).castSucc)).val = V.d := by
    have eq : Fin.cast hc₁ (Fin.last Y.d).castSucc = y₁ := Fin.ext (by simp [hy₁])
    rw [eq,hs₁]
    exact slotLast _ rfl
  have ord₁ : (q₁.ordinary (Fin.cast hn₁ (Fin.last a))).val = e+a := by
    rw [pass₁.1]
    simp only [Fin.val_cast,Fin.val_last]
    omega
  have hj₁' : j₁ = .absorb ((PacketFormula.deriv (Fin.last (e+a)))^[p-1]
      (.base (Fin.last V.d).castSucc) : PacketFormula (V.d+2) (e+a+1) V.m V.k) := by
    rw [hj₁,PacketFormula.map_iterate_deriv_any]
    simp only [PacketFormula.map,Function.comp_apply]
    exact Instruction.absorb_derivative_congr (by omega) (by omega)
      (rec₀.2.1.counts.1) (rec₀.2.1.counts.2) _ _ (by rw [ord₁]; rfl) _ _ (by rw [slot₁]; rfl)
  have dD₂ : D₂.d = D₁.d+1 := rec₁.2.1.names_absorb hj₁'
  have dE₂ : E₂.d = E₁.d+1 := act₁.names_absorb rfl
  -- the passive insertion
  have hj₂ : j₂ = .passive (0 : Space 1) := Retention.step_passive_same rec₂.1
  have dD₃ : D₃.d = D₂.d := rec₂.2.1.names_other (by rw [hj₂]; intro _ _ _ _ _ h; cases h)
  have dE₃ : E₃.d = E₂.d := act₂.names_other (by intro _ _ _ _ _ h; cases h)
  -- the interchange
  have hj₃ := Retention.step_regular_affine pass₃ size₃ b u 0 rec₃.1
  have dD₄ : D₄.d = D₃.d := rec₃.2.1.names_other (by rw [hj₃]; intro _ _ _ _ _ h; cases h)
  have dE₄ : E₄.d = E₃.d := act₃.names_other (by intro _ _ _ _ _ h; cases h)
  -- the regular equation
  have hm₄ : D₄.m = V.m :=
    rec₃.2.1.counts.1.trans (rec₂.2.1.counts.1.trans (rec₁.2.1.counts.1.trans rec₀.2.1.counts.1))
  have hk₄ : D₄.k = V.k :=
    rec₃.2.1.counts.2.trans (rec₂.2.1.counts.2.trans (rec₁.2.1.counts.2.trans rec₀.2.1.counts.2))
  have slot₄ : ∀ x : Fin (E₄.d+1), x.val = Y.d+2 → (q₄.slot x).val = V.d+2 := by
    intro x hx
    let x₂ : Fin (E₂.d+1) := ⟨Y.d+2,by omega⟩
    have new₂ : (q₂.slot x₂).val = V.d+2 := by
      rw [rec₁.2.2.2.2.2.1 x₂ (by change E₁.d < Y.d+2; omega)]
      change D₁.d + (Y.d+2 - E₁.d) = V.d+2
      omega
    obtain ⟨y₃,hy₃,hs₃⟩ := rec₂.2.2.2.2.1 x₂
    obtain ⟨y₄,hy₄,hs₄⟩ := rec₃.2.2.2.2.1 y₃
    have eq : x = y₄ := Fin.ext (by rw [hx,hy₄,hy₃])
    rw [eq,hs₄,hs₃,new₂]
  have hj₄ := Retention.step_regular_equation pass₄ size₄ hm₄ hk₄
    (show D₄.d = V.d+2 by omega) slot₄ rec₄.1
  have dD₅ : D₅.d = D₄.d+1 := rec₄.2.1.names_absorb hj₄
  have dE₅ : E₅.d = E₄.d+1 := act₄.names_absorb rfl
  -- the solve
  have slot₅ : ∀ x : Fin (E₅.d+1), x.val = Y.d+2+1 → (q₅.slot x).val = V.d+2+1 := by
    intro x hx
    rw [rec₄.2.2.2.2.2.1 x (by omega),hx]
    omega
  have hj₅ := Retention.step_last_solve pass₅ size₅ (show D₅.d = V.d+2+1 by omega) slot₅
    (Fin.append b (0 : Space 1)) u act₅ rec₅.2.1 rec₅.1
  rw [← append_one_assoc_any (0 : Space e) b (0 : Space 1)] at hj₅
  refine ⟨e+a,dimV,q.ordinary (Fin.cast hn₀ z),by omega,Fin.append (0 : Space e) b,?_⟩
  rw [hj₀',hj₁',hj₂,hj₃,hj₄,hj₅]
  rfl


set_option maxHeartbeats 2000000 in
/-- A replay of a store followed by an affine normalization is a store on
the replaying chart followed by an affine move from its origin; the stored
name is the next new name of the replaying chart. -/
theorem axis_block {X J E' D' : Endpoint source} {q : Retention X J} {r : Retention E' D'}
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c : Space N₁) (L : Space N₁ ≃L[ℝ] Space N₁)
    {js : List Instruction} (trace : q.Trace r [.absorb f,.affine b₀ c L] js) :
    (∃ (f' : J.Expression) (c' : Space J.n) (L' : Space J.n ≃L[ℝ] Space J.n),
      js = [.absorb f',.affine J.b c' L']) ∧ r.Passive ∧ D'.n - E'.n = J.n - X.n ∧
      E'.d = X.d+1 ∧ D'.d = J.d+1 ∧ (∀ x : Fin (E'.d+1), x.val = X.d+1 → (r.slot x).val = J.d+1) ∧
      D'.n = J.n := by
  obtain ⟨E₁,D₁,q₁,j₀,js₁,rfl,act₀,_,rec₀,tr₁⟩ := trace.cons_inv (fun _ h => by cases h)
  obtain ⟨E₂,D₂,q₂,j₁,js₂,rfl,act₁,_,rec₁,tr₂⟩ := tr₁.cons_inv (fun _ h => by cases h)
  obtain ⟨rfl,hE,hD,hr⟩ := tr₂.nil_inv_eq
  subst hE
  subst hD
  have hr' := eq_of_heq hr
  subst hr'
  obtain ⟨hc₀,hn₀,hm₀,hk₀,hj₀⟩ := Retention.step_absorb_map rec₀.1
  have shape₀ := rec₀.2.1.absorb_shape hj₀
  have dD₁ : D₁.d = J.d+1 := rec₀.2.1.names_absorb hj₀
  have dE₁ : E₁.d = X.d+1 := act₀.names_absorb rfl
  rcases rec₁.1 with ⟨_,bad,_⟩ | ⟨c₁,L₁,c₁',L₁',old,new,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨c',L',hj₁⟩ := affine_retype D₁.b c₁' L₁' shape₀.1 shape₀.2
  have dD₂ : D₂.d = D₁.d := rec₁.2.1.names_other (by rw [new]; intro _ _ _ _ _ h; cases h)
  have dE₂ : E₂.d = E₁.d := act₁.names_other (by intro _ _ _ _ _ h; cases h)
  have nD₁ : D₁.n = J.n := rec₀.2.1.ordinary_absorb hj₀
  have nD₂ : D₂.n = D₁.n := rec₁.2.1.ordinary_affine new
  refine ⟨⟨_,c',L',by rw [hj₀,new,hj₁]⟩,rec₁.2.2.2.1,?_,by omega,by omega,?_,nD₂.trans nD₁⟩
  · exact (rec₁.2.2.1.2.2.2.symm.trans rec₀.2.2.1.2.2.2.symm)
  · intro x hx
    let x₁ : Fin (E₁.d+1) := ⟨X.d+1,by omega⟩
    have new₁ : (q₁.slot x₁).val = J.d+1 := by
      rw [rec₀.2.2.2.2.2.1 x₁ (by change X.d < X.d+1; omega)]
      change J.d + (X.d+1 - X.d) = J.d+1
      omega
    obtain ⟨y₂,hy₂,hs₂⟩ := rec₁.2.2.2.2.1 x₁
    have eq : x = y₂ := Fin.ext (by rw [hx,hy₂])
    rw [eq,hs₂,new₁]

end Retention.Trace

#print axioms PacketFormula.map_centerSum_any
#print axioms Instruction.absorb_derivative_congr
#print axioms Retention.step_absorb_map
#print axioms Retention.step_passive_same
#print axioms Retention.step_regular_affine
#print axioms Retention.step_regular_equation
#print axioms Retention.step_last_solve
#print axioms Retention.Trace.cons_inv
#print axioms Retention.Trace.nil_inv
#print axioms Retention.Trace.nil_inv_eq
#print axioms Retention.Trace.regular_center_block
#print axioms ActualStep.absorb_shape
#print axioms ActualStep.ordinary_absorb
#print axioms ActualStep.ordinary_affine
#print axioms Retention.Trace.axis_block

end Hilbert16.CleanRoom
