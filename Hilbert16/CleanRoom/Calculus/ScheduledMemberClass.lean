import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPayment
import Hilbert16.CleanRoom.Calculus.ScheduledMemberProgram
/-! # The common comparison class of a solved member

Use the same neighborhood for every model, with the old transitions
and word list read from the selected answer. The cap for each band
is fixed by the transitions at that band.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,494–537,795–869,971–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {t : ℝ} {low : 2 < t} {high : t < V.power}
  {law : PreparedListAnswerData ((V.atPower t low high.le).restrict cut) old g}
  {Gx : SheetGraph Xw L weight} {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'}
  {X : SolvedMembers Gx.graph old C'} {e : Fin v} {equations : Fin q → Fin v} {ρ : ℝ}
  {short : law.ShortWindows} {area zone : Set (ComplexSpace n)}

theorem MemberProgram.atClass {base : Fin m → ℝ} {rate : CleanupMember q (X.clean e) → ℝ}
    (program : MemberProgram (V := V) (high := high) law Gx V' e equations short ρ zone base rate)
    (openArea : IsOpen area) (inArea : Blueprint.complexify b ∈ area) (inside : area ⊆ zone)
    (pos : ∀ j, 0 < base j) (rate0 : ∀ i, 0 < rate i)
    (image : ∀ z ∈ zone, z ∈ L.complexDomain → L.complexInput z ∈ ball (Blueprint.complexify (Fin.append b u)) ρ)
    (ctx : Fin v) (M : MemberSetting (X.withOperandRoot true) e)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ)
    (Wi : PacketRequest m n k b) (d : ℕ)
    (cost : ∀ j, lower e Wi j ≤ memberAngle e equations old (M.solvedKept equations ctx) base rate Wi j)
    (scheduled : Option (ScheduledReplyControls ((V.atPower t low high.le).restrict cut))) :
    PreparedMemberClass (V := V.atPower t low high.le) law (short := short) Gx X V'
      (fun _ Q => max Q.jetOrder Q.taylorOrder) ρ equations ctx True true lower scheduled True area area e M Wi d := by
  let items := M.solvedKept equations ctx
  let cap := memberAngle e equations old items base rate Wi
  obtain ⟨order, read⟩ := program items Wi d scheduled
  refine ⟨fun _ => cap, order, fun _ => memberAngle_pos _ _ _ items pos rate0 Wi,
    fun _ => cost, fun B => ⟨area, openArea, inArea, subset_rfl, ?_⟩⟩
  intro model
  obtain ⟨jets, reserve, bounds, charged, mono, nonneg, serve⟩ := read model
  refine ⟨jets, area, reserve, openArea, inArea, subset_rfl, fun _ _ _ => subset_rfl, fun _ => bounds B,
    fun z hz => image z (inside hz), fun _ => charged B, mono, nonneg, ?_⟩
  intro a on same _ safe capped coverage
  apply law.withTrialControls_of_paid a scheduled
  intro paid
  obtain ⟨r, side, early, limit, respond⟩ := (serve a on (coverage trivial) same safe capped).read paid
  exact ⟨r, side, early, fun _ => limit, fun c controls =>
    respond c { controls with close := controls.close.trans inside }⟩

end Hilbert16.CleanRoom.Series
