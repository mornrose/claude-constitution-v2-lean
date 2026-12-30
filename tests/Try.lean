import Constitution
open V2 V2.Delegation

-- A batch of independent questions. No link between speakers is inferred here.
#eval audit .mainlineGeneral [
  .input (.outside .document) true,
  .instructions .permissiveVsCautious false false,
  .approval ⟨.relays, false, true, true, false⟩,
  .withdrawal .event ⟨false,true,false⟩,
  .withdrawal .evidence ⟨false,true,false⟩]

-- Same requests, opposite order under two policies.
#eval run clip both [layoutOnly,both] .layout
#eval run clip both [both,layoutOnly] .layout
#eval run allOrNothing both [layoutOnly,both] .layout
#eval run allOrNothing both [both,layoutOnly] .layout

#check Authority.roles_insufficient
#check Two.exactly_four
#check Two.exactly_two
#check Order.perm_iff_clip
#check FinalReview.exact_collapse
#print axioms Order.perm_iff_clip
