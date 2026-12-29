import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.SheetClauses
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
/-! # Restricting the read of recorded sheets

One root construction serves lower derivative orders, a smaller
ordinary room and terminal ball, and points with a later lead.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,795–869,927–1004`.
-/
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {src : Set (Space (n + k))} {S₀ : CoreSquare P} {D : PacketCore Tag F (n + q) (Fin.append b u)}
  {room : CoreRoom S₀} {branch : RealOrdinaryBranch room.problem}
  {scheme : CentreScheme F n q} {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {tag : Tag}
  {V V' : Set (Space n)} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {weight power : ℝ} {N broad M M' : ℕ} {ρ ρ' broadRadius C p lead lead' : ℝ}

/-- The recorded roots are the same when only the scope of the read is
restricted. -/
theorem RoomFamilySheets.restrictRead
    (sheets : RoomFamilySheets S src D room branch scheme old tag V A weight power N broad M ρ broadRadius C p lead)
    (sub : V' ⊆ V) (orders : M' ≤ M) (radius : ρ' ≤ ρ) (farther : lead ≤ lead') :
    RoomFamilySheets S src D room branch scheme old tag V' A weight power N broad M' ρ' broadRadius C p lead' := by
  constructor
  · obtain ⟨far, common, root⟩ := sheets.root
    exact ⟨far, common, fun i sign j z point => root i sign j z (point.weaken sub (fun _ h => h) farther)⟩
  · intro price ε positive
    obtain ⟨far, common, bounds⟩ := sheets.bounds price ε positive
    refine ⟨far, common, fun i sign j z point sheet recorded => ?_⟩
    obtain ⟨atSheet, nearSeam⟩ := bounds i sign j z (point.weaken sub (fun _ h => h) farther) sheet recorded
    refine ⟨atSheet.mono orders le_rfl, fun near f => ?_⟩
    obtain ⟨join, terminal⟩ := nearSeam near f
    exact ⟨fun h next kept word short => join h next kept word (short.trans orders),
      ⟨fun h v smooth zero close word short =>
        terminal.1 h v smooth zero (ball_subset_ball radius close) word (short.trans orders), terminal.2⟩⟩

end Hilbert16.CleanRoom
