%%%kod w wiekszosci generowany przez o4-mini

%===============================================================================
%  peeler: Simulate your “unique‐neighbor peeling” for M = |E| rounds.
%===============================================================================

%-------------------------
% 1) Problem parameters  
%-------------------------
int: Vn;                     % Number of vertices
% we index vertices as 1..Vn
set of int: V = 1..Vn;       

int: En;                     % Number of edges
% we index edges as 1..En
set of int: E = 1..En;       

int: K;                      % Max weight, and max degree‐option

% edge endpoints, length En each
array[E] of V: edge_u;       % u‐end of e
array[E] of V: edge_v;       % v‐end of e

% We will do exactly M = En peeling steps
int: M = En;                 


%-------------------------
% 2) Decision variables  
%-------------------------

% 2.1) Weights on edges  w[e] in 0..K
array[E] of var K-1..K: w;%%!!!

% 2.2) Initial allowed degrees per vertex
% degs_init[v,d] = true  <=>  d ∈ degs(v) initially
array[V, 0..K] of var bool: degs_init;

array[V] of var 0..K: missing_value;       % v‐end of e

constraint forall(i in V)(not degs_init[i, missing_value[i]]);

array[E] of var E: lower_w;
constraint forall(i in E)(w[lower_w[i]] = K-1);

% constraint forall(i,j,u in V)(forall (k in 0..K)  ( (not degs_init[u,k] /\ not degs_init[i,k] /\ not degs_init[j,k]) 
% -> (i = j \/ i = u \/ j = u) ) );
%%some random constraint !!


%-------------------------
% 3) Simulation state  
%-------------------------

% 3.1) Which edge is peeled at each round t=1..M
array[1..M] of var E: et;

% 3.2) For that chosen edge, which orientation:
%       orient[t]=true  =>  a=A is edge_u[et], b=B is edge_v[et]
%       orient[t]=false =>  roles swapped
array[1..M] of var bool: orient;

% 3.3) Which d ∈ degs(a) we use at round t
array[1..M] of var 0..K: dt;


% 3.4) Helper functions for endpoints at round t
function var V: A(int: t) = 
    if orient[t] 
    then edge_u[et[t]]   % when orient=true, a is u-endpoint
    else edge_v[et[t]]   % else a is v-endpoint
    endif;

function var V: B(int: t) =
    if orient[t]
    then edge_v[et[t]]   % when orient=true, b is v-endpoint
    else edge_u[et[t]]   % else b is u-endpoint
    endif;


array[1..M] of var V: at;
constraint forall(t in 1..M)(at[t] = A(t));

% 3.5) active[t,e] = is edge e still present at start of round t?
array[1..M+1, E] of var bool: active;

% initially all edges are present
constraint forall(e in E)(
  active[1,e] = true
);

% once we peel edge et[t] at round t, it is gone thereafter
constraint forall(t in 1..M, e in E)(
  active[t+1,e] = (active[t,e] /\ (et[t] != e))
);


% 3.6) degs[t,v,d] = is degree‐option d still allowed at vertex v at start of round t?
array[1..M+1, V, 0..K] of var bool: degs;

% initially: degs[1,v,d] = degs_init[v,d]
constraint forall(v in V, d in 0..K)(
  degs[1,v,d] = degs_init[v,d]
);

% when we peel (a,d) -> (b,c) = (A(t),dt[t]) -> (B(t),c)
% we must have those options available at t, and remove them at t+1
constraint forall(t in 1..M)(
  let {
    var V:  a = A(t),            % the picked a
    var int: d = dt[t],          % the picked d at a
    var V:  b = B(t),            % the matched neighbor
    var int: c = w[et[t]] - d    % c = w(edge) − d
  } in
    % these two options must exist at round t
    degs[t,a,d] = true /\
    degs[t,b,c] = true /\
    % they vanish in the next round
    degs[t+1,a,d] = false /\
    degs[t+1,b,c] = false /\
    % every other (v,d') remains unchanged
    forall(v in V, d2 in 0..K where not (v=a /\ d2=d) /\ not (v=b /\ d2=c)) (
      degs[t+1,v,d2] = degs[t,v,d2]
    )
);


%-------------------------
% 4) “Unique neighbor” constraint at each round
%-------------------------
constraint forall(t in 1..M)(
  let {
    var V:  a  = A(t),     % the peeling vertex
    var int: d  = dt[t],   % the chosen degree at a
    var int: e0 = et[t]    % the chosen edge
  } in
    % (4.1) the chosen edge must still be active
    active[t,e0] = true /\
    % (4.2) d must be allowed at a, and c at b
    degs[t,a,d] = true /\
    let { var V: b = B(t) } in
      degs[t,b, w[e0] - d] = true /\
    % (4.3) Among all ACTIVE edges incident to a,
    %       exactly one has w[e] - d allowed at its other end
    sum(e in E)(
      bool2int(
        active[t,e]                       % edge is still here
        /\
        ((edge_u[e]=a \/ edge_v[e]=a))   % it's incident to a
        /\
        let {
          var V:  nbr = if edge_u[e]=a then edge_v[e] else edge_u[e] endif,
          var int: cc  = w[e] - d
        } in
          degs[t,nbr,cc]                 % that other end allows cc
      )
    ) = 1
);


%-------------------------
% 5) End‐state: no edges remain
%-------------------------
constraint forall(e in E)(
  active[M+1,e] = false
);


%-------------------------
% 6) Sanity: each vertex must start with ≥1 option
%-------------------------
constraint forall(v in V)(
  sum(d in 0..K)( bool2int(degs_init[v,d]) ) >= 1
);

var int: q;
constraint q = sum(i in E)(w[i]);
constraint sum(i in V, j in 0..K)(degs_init[i,j]*j) = q;


constraint sum(v in V, d in 0..K)(bool2int(degs_init[v,d])) = 2 * En; %%!!! - dodany po rozmowie z GPT5
%-------------------------
% 7) Solve (just SAT)
%-------------------------
% solve minimize sum(i in V)(missing_value[i]);

% constraint forall(i in 1..Vn-1)(missing_value[i] <= missing_value[i+1]);

solve minimize sum(i,j in V)(bool2int(missing_value[i] != missing_value[j]) );
% solve maximize sum(i,j in V)(bool2int(missing_value[i] != missing_value[j]) );

% solve satisfy;
 %solve maximize sum(i in E) ( (i+1) * (4 * En) * w[i] );
 
%  solve
% :: seq_search([
%      int_search([w[e] | e in E], first_fail, indomain_max),
% %      bool_search([degs_init[v,d] | v in V, d in 0..K], first_fail, indomain_max)
%    ])
% maximize sum(e in E)(w[e]);

 
%  solve maximize sum(i in E) (w[i] );