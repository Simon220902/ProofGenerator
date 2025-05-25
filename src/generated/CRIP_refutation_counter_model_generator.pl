% Code from "Implementation of a loop-free method for construction of counter-models for intuitionistic propositional logic" by Roy Dyckhoff & Luis Pinto


% syntax.pl %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%% % SYNTAX
:-op(500,xfy,[&,#]).
:-op(600,yfx,-->).
:-op(650,yfx,<->).
:-op(700,yfx,=>).
:-op(400,fy,~).
% absurdity is represented by the atom ’ff’. % atoms are represented by Prolog atoms.


% library.pl %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%% % LIBRARY utilities
member(H,[H|_]).
member(H,[_|T]):- member(H,T).
not_member(_,[]).
not_member(X,[H|T]):- X\==H, not_member(X,T).
member3(H,[H|T],T).
member3(H,[H1|T],[H1|T1]):- member3(H,T,T1).

append([],L,L).
append([H|T],L,[H|T1]):- append(T,L,T1).
disjoint([],_).
disjoint([H|T],L):- not_member(H,L), disjoint(T,L).
subset( [],_ ).
subset( [Elem|Set],Set1 ):- member(Elem,Set1), subset(Set,Set1).
add_set( [],Set,Set ).
add_set( [Elem|Elems],Set,Set1 ):-
    	(	member(Elem,Set),!,
            Set2=Set
        ;
        	Set2=[Elem|Set]
        ) , 
	    add_set(Elems,Set2,Set1).


check( KS, F) :-
  (	ks(KS),
	!,
	nl, write('THE STRUCTURE IS A KRIPKE STRUCTURE.')
  ;
  	nl, write('NOT A KRIPKE STRUCTURE. AAARRRGGGHHH!!!') , fail
  ),
  ( forces(F,KS),
      !,
      nl, write('but NOT A COUNTER_MODEL. AAARRRGGGHHH!!!'), fail
  ;
	  nl,write('IN FACT A COUNTER-MODEL.')  
).



ks(K):- ks1(K,[]).
ks1( k(Ats, Ks), Ats1 ) :- subset(Ats1, Ats), ks2(Ks, Ats).
ks2( [], _ ).
ks2([K|Ks],Ats):- ks1(K, Ats), ks2(Ks, Ats).


forces(A&B,K):- forces(A,K), forces(B,K).
forces(A#B,K):- ( forces(A,K),! ; forces(B,K) ).
forces( A --> B, K ):- force_impl(A,B,K).
forces( ff, _ ) :- !, fail.
forces( At, k(Ats, _) ):- atomic(At), member(At,Ats), !.

force_impl( A, B, K ) :- forces(A, K), !,
forces(B, K).
force_impl( A, B, k(_, Ks) ) :- force_impl_all(Ks, A, B).
force_impl_all( [], _, _ ).
force_impl_all( [ K | Ks], A, B ) :- force_impl(A,B,K), force_impl_all(Ks, A, B).

decide( F ):-
    unfold_neg(F,G),
    nl, write(F),
    nl,
    (	unprovable([] => [G],KS),
	    write('Counter Model: '),
        pretty_print(KS),
        check(KS, G)
    ;
    	write('Provable')
    ), nl.


unprovable( Ant => Succ,KS ):-
    member3(A & B,Ant,Ant1),
	!,
% A,B,T =/=> T’
% =============== Rule (1)
% A&B,T =/=> T’
	add_set([A,B],Ant1,Ant2),
    unprovable(Ant2 => Succ,KS)
	, write('Rule(1)').

unprovable( Ant => Succ,KS ):-
    member3(A # B,Succ,Succ1),
    !,
% T =/=> T’,A,B
% =============== Rule (6)
% T =/=> T’,A#B
	add_set([A,B],Succ1,Succ2),
	unprovable(Ant => Succ2,KS)
    	, write('Rule(6)').


unprovable( Ant => Succ,KS ):-
    member3(A --> B,Ant,Ant1),
    (   
        atomic(A),
        member(A,Ant1),
        !,
        % p,B,T =/= T'
        % ================= [p atomic] Rule (7)
        % p,p-->B,T =/= T'
        add_set([B],Ant1,Ant2),
        unprovable(Ant2 => Succ,KS)
    	, write('Rule(7)')
    ;   
        (   
            A = C&D,
            !,
            % C-->(D-->B),T =/= T'
            % ===================== Rule (9)
            % (C&D)-->B,T =/= T'
            add_set([C-->(D-->B)],Ant1,Ant2),
            unprovable(Ant2 => Succ,KS)
        		, write('Rule(9)')
        ;   
            A = C#D,
            !,
            % C-->B,D-->B,T =/= T'
            % ===================== Rule (8)
            % (C#D)-->B,T =/= T'
            add_set([C-->B,D-->B],Ant1,Ant2),
            unprovable(Ant2 => Succ,KS)
        	, write('Rule(8)')
        )
    ).

unprovable( Ant => Succ,KS ):-
    member3(A & B,Succ,Succ1),
    !,
    (
        % T =/=> T’,A
        % =============== Rule (2)
        % T =/=> T’,A&B
		add_set([A],Succ1,Succ2),
        unprovable(Ant => Succ2,KS),!
    	, write('Rule(2)')
	;
		% T =/=> T’,B
		% =============== Rule (3)
		% T =/=> T’,A&B
		add_set([B],Succ1,Succ2),
        unprovable(Ant => Succ2,KS)
    	, write('Rule(3)')
).

unprovable( Ant => Succ,KS ):-
    member3(A # B,Ant,Ant1),
	!,
	(
      % A,T =/=> T’
      % =============== Rule (4)
      % A#B,T =/=> T’
      add_set([A],Ant1,Ant2),
      unprovable(Ant2 => Succ,KS),!
    	, write('Rule(4)')
    ;
      % B,T =/=> T’
      % =============== Rule (5)
      % A#B,T =/=> T’
      add_set([B],Ant1,Ant2),
      unprovable(Ant2 => Succ,KS)
    	, write('Rule(5)')
    ).

unprovable( Ant => [A-->B],KS ):-
    !,
	% T,A =/=> B
	% =============== Rule (11’) [Extra optimisation..]
	% T =/=> A-->B
	add_set([A],Ant,Ant1),
    unprovable(Ant1 => [B],KS)
    	, write('Rule(11´)').

unprovable( Ant => Succ,KS ):-
	% B,T =/=> T’
	% --------------------- Rule (10)
	% (C-->D)-->B,T =/=> T’
	member3((_-->_)-->B,Ant,Ant1),
    add_set([B],Ant1,Ant2),
    unprovable(Ant2 => Succ,KS)
	, write('Rule(10)').


unprovable( Ant => Succ, k(As,KSs) ):-
	% Rule 11 general.
	coll_nested_impl(Ant,NIs,Ant1), % so Ant1 is T
    atom_impl_or_atoms(Ant1, AIs, As),
		% check that T is just atoms or atomic imps
	disjoint(AIs, As),
    coll_impl_right(Succ,IsR, Succ1),
    just_atoms(Succ1),
    not_member(ff, Ant1),
    disjoint(As, Succ1),
    unprovable_list1(NIs,Ant, KSs1),
    unprovable_list2(IsR,Ant, KSs2),
    append(KSs1,KSs2,KSs)
    , write('Rule(11)').


unprovable_list1( [],_,[] ).
unprovable_list1( [Imp|NIs],Ant,[KS|KSs] ):-
	Imp = (C -->D) --> B,
    member3( Imp, Ant, Antstar),
    unprovable( [C, D-->B | Antstar] => [D], KS),
    unprovable_list1(NIs,Ant,KSs).

unprovable_list2( [],_,[] ).
unprovable_list2( [E-->F|IsR],Ant,[KS|KSs] ):-
    add_set([E],Ant,Ant1),
    unprovable(Ant1 => [F],KS),
    unprovable_list2(IsR,Ant,KSs).

atom_impl_or_atoms( [],[], []).
atom_impl_or_atoms( [(P --> _)|Fs],[P|Ats1], Ats2 ):-
	atomic(P),
	!,
	atom_impl_or_atoms(Fs, Ats1, Ats2).
atom_impl_or_atoms( [Q|Fs], Ats1, [Q|Ats2] ):-
    atomic(Q),
    atom_impl_or_atoms(Fs, Ats1, Ats2).
just_atoms( [] ).
just_atoms( [F|Fs] ):-
	atomic(F),
	just_atoms(Fs).

unfold_neg( A & B,A1 & B1 ):- unfold_neg(A,A1), unfold_neg(B,B1).
unfold_neg( A # B,A1 # B1 ):- unfold_neg(A,A1), unfold_neg(B,B1).
unfold_neg( A --> B,A1 --> B1 ):- unfold_neg(A,A1), unfold_neg(B,B1).
unfold_neg( A <-> B,(A1 --> B1)&(B1 -->A1) ):- unfold_neg(A,A1), unfold_neg(B,B1).
unfold_neg( ~ A,A1 --> ff ):- unfold_neg(A,A1).
unfold_neg( A,A ):- atomic(A).

coll_nested_impl( [NImp|L],[NImp|L1],L2 ):-
	NImp=((_-->_)-->_),
    !,
    coll_nested_impl(L,L1,L2).
coll_nested_impl( [F|L],L1,[F|L2] ):- coll_nested_impl(L,L1,L2).
coll_nested_impl( [],[],[] ).


coll_impl_right( [F|L],[F|L1], L2 ):-
    F=(_-->_),
    !,
    coll_impl_right(L,L1, L2).
coll_impl_right( [F|L],L1,[F|L2] ):- coll_impl_right(L,L1,L2).
coll_impl_right( [],[],[] ).

coll_atoms( [A|L],[A|L1] ):-
    atomic(A),
    !,
    coll_atoms(L,L1).
coll_atoms( [_|L],L1 ):- coll_atoms(L,L1).
coll_atoms( [],[] ).


pretty_print( KS ) :- pretty_print(KS, 0, 0,_).
% N is the indentation
% W is the world index
% final W2 is the next world index to use
pretty_print( k(Ats,Ks) ,N, W, W2 ):-
    print_world(Ats,N, W, W1),
	N1 is N+1,
    pretty_print_list(Ks,N1, W1, W2).

pretty_print_list( [],_, W, W ).
pretty_print_list( [H|T],N, W, W2 ):-
	pretty_print( H, N, W, W1),
    pretty_print_list( T,N, W1, W2).

print_world( Ats,N, W, W1 ):-
    nl,
    printN(N),
    write(W),
    write(' |= '),
    W1 is W+1,
    write(Ats).

printN( 0 ):- !.
printN( N ):-
    write(' '),
    N1 is N-1,
    printN(N1).

% OUR SEQUENT THAT DIDN'T WORK
% (B\rightarrow\bot) \rightarrow ((\bot\rightarrow\bot)\rightarrow A)
% (b --> ff) --> ((ff --> ff) --> a)
% \nRightarrow
% (B \rightarrow A) \rightarrow ((\bot \rightarrow \bot)\land A)
% (b --> a) --> ((ff --> ff)&a)
% In this syntax instead:
%decide( ((b --> ff) --> ((ff --> ff) --> a)) --> ((b --> a) --> ((ff --> ff)&a))).


% unprovable([(b --> ff) --> ((ff --> ff) --> a)] => [(b --> a) --> ((ff --> ff)&a)],KS).












