import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RawMove
/-! # Finite stacks with retained raw operands -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

section

variable {Tag : Type} {M K l d q s : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
  {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)
  (indices : Fin q → Fin (d+1)) (reg : Stage.Regular Y indices)
  (ok : (Stage.solveWithRaws Y W indices H.ready reg).isSome)
  (fs : Fin s → PacketFormula (d+1) (l+q) M K)
  (formed : (Stage.evaluateList Y W fs).isSome)

/-- The first graph is exactly the one selected in the chart
history. Read the simultaneous output of its old-operand rule.
Source: `04-calculus.tex:210–241,1068–1087`. -/
theorem StageHistory.rawLibrary :
    Stage.RawLibrary ((Stage.solveWithRaws Y W indices H.ready reg).get ok).2.2.1
      (H.oldList fs formed) :=
  H.raws_of_solve indices reg ok fs formed

end

/-- A stack starts at a reached history. Its first graph can keep
the additional expressions transported by that very history. A
later formula may use any of the slots. Only the equations of the
next square problem and its context need be positive.
Source: `04-calculus.tex:191–241,1068–1105`. -/
inductive RawStack (source : RootCertificate P A) {M K : ℕ} {G : FlagSignature M K} :
    {Tag : Type} → {l d : ℕ} → {c : Space l} →
    (Y : Fin (d+1) → RealPacketField Tag G l c) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {l d : ℕ} {c : Space l}
      {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
      (H : StageHistory source Y B) : RawStack source Y B
  | carry {Tag : Type} {l d q s : ℕ} {c : Space l} {r : Space q}
      {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
      {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
      (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
      (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
      (fs : Fin s → PacketFormula (d+1) (l+q) M K) (formed : (Stage.evaluateList Y B fs).isSome)
      (sub : ℕ → ℕ) (strict : StrictMono sub)
      (along : RegimeAt (((H.rawLibrary idx reg ok fs formed).slots 0).core)
        (fun a => eraseGraphState (B.point (sub a)))) :
      RawStack source (H.rawLibrary idx reg ok fs formed).slots along.choose
  | store {Tag : Type} {l d : ℕ} {c : Space l}
      {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
      (earlier : RawStack source Y B) (f : PacketFormula (d+1) l M K)
      (adm : Stage.wellFormed Y B f) (ok : (f.interpret Y B).isSome)
      (cut : Stage.canStore Y B f ok) (sub : ℕ → ℕ) (strict : StrictMono sub)
      (along : RegimeAt (Stage.store Y B f ok cut 0).core (B.point ∘ sub)) :
      RawStack source (Stage.store Y B f ok cut) along.choose
  | move {Tag : Type} {l n d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d+1) → RealPacketField Tag G n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : RawStack source Y B) (M : Move b c) (built : M.RawPull Y)
      (sub : ℕ → ℕ) (strict : StrictMono sub)
      (along : RegimeAt (M.rawSlots Y built 0).core (M.sample K (B.point ∘ sub))) :
      RawStack source (M.rawSlots Y built) along.choose
  | narrow {Tag : Type} {l d : ℕ} {c : Space l}
      {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
      (earlier : RawStack source Y B) (U : Set (Space l)) (W : Set (Space K))
      (cut : Stage.cuttable Y U W) (points : ∀ a, B.point a ∈ productSet U W) :
      RawStack source (Stage.cut Y U W cut) (Stage.cutAnchors Y B U W cut points)
  | select {Tag : Type} {l d : ℕ} {c : Space l}
      {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
      (earlier : RawStack source Y B) (sub : ℕ → ℕ) (strict : StrictMono sub) :
      RawStack source Y (reindex B sub strict)
  | solve {Tag : Type} {l d q s : ℕ} {c : Space l} {r : Space q}
      {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
      {B : PacketRegimeWitness (Y 0).core} (earlier : RawStack source Y B)
      (idx : Fin q → Fin (d+1)) (ready : Stage.SolverReady (Stage.subsystem Y idx))
      (reg : Stage.Regular (Stage.subsystem Y idx) Fin.succ)
      (built : Stage.RawStep Y B idx ready reg)
      (fs : Fin s → PacketFormula (d+1) (l+q) M K)
      (formed : (Stage.evaluateList Y B fs).isSome)
      (sub : ℕ → ℕ) (strict : StrictMono sub)
      (along : RegimeAt ((built.library fs formed).slots 0).core
        (fun a => eraseGraphState (B.point (sub a)))) :
      RawStack source (built.library fs formed).slots along.choose

end Hilbert16.CleanRoom
