# A to-do app

The first whole app in roleplay. It runs in memory, with all its tests: `roleplay test testdata/todo`.

There are three layers: a team has lists, and a list has to-dos. A list without a team is its owner's alone. Teams and their roles are those of [domain.md](domain.md), with two procedures more, for a screen: `listTeams()` gives the teams somebody owns or is in. `listMembers(team)` gives the team's people with their roles to its owner. A member gets only their own line, and anybody else gets none. Owning a team gives no line in it. An owner who gives themselves a role has one, like everybody else.

This is the file with the lists. It has nine tests with rows too, of which one stands here. The others are in [todos.roleplay](../testdata/todo/todos.roleplay), and the other two files beside it.

```lang
// todos

from teams take { Team, TeamMember, TeamRole, reader, editor }

table TodoList
  owner: User
  team: optional Team
  name: text(1 to 100)

  can
    read: owner, reader(team), editor(team)
    attach: owner, editor(team)
    add: owner
    edit(name): owner, editor(team)
    edit(team): owner
    remove: owner

table Todo
  inside: partOf TodoList
  title: text(1 to 200)
  finished: boolean

  can
    read: inside.owner, reader(inside.team), editor(inside.team)
    add: inside.owner, editor(inside.team)
    edit(title, finished): inside.owner, editor(inside.team)
    remove: inside.owner, editor(inside.team)
```

## The lists

```lang
procedure listLists()
  fails: "Failed to list the lists."

  return list TodoList newest limit 100 pick { id, name, team }

procedure createList(name: TodoList.name)
  fails: "Failed to create the list."
  only: adds TodoList

  const made = new TodoList { owner: me, name }
  save made
  return made pick { id, name }

procedure renameList(id: TodoList.id, newName: TodoList.name)
  fails: "Failed to rename the list."
  only: edits TodoList where { id }

  const found = read TodoList where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { name: newName }
  return Done

procedure shareList(id: TodoList.id, newTeam: TodoList.team)
  fails: "Failed to share the list."
  only: edits TodoList where { id }

  const found = read TodoList where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { team: newTeam }
  return Done

procedure deleteList(id: TodoList.id)
  fails: "Failed to delete the list."
  only: removes TodoList where { id }

  const found = read TodoList where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

## The to-dos

```lang
procedure listTodos(inside: TodoList.id)
  fails: "Failed to list the to-dos."

  return list Todo where { inside } newest limit 100 pick { id, title, finished }

procedure addTodo(inside: TodoList.id, title: Todo.title)
  fails: "Failed to add the to-do."
  only: adds Todo where { inside }

  const made = new Todo { inside, title, finished: false }
  save made
  return made pick { id, title, finished }

procedure renameTodo(id: Todo.id, newTitle: Todo.title)
  fails: "Failed to rename the to-do."
  only: edits Todo where { id }

  const found = read Todo where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { title: newTitle }
  return Done

procedure finishTodo(id: Todo.id, finished: boolean)
  fails: "Failed to save the to-do."
  only: edits Todo where { id }

  const found = read Todo where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { finished: finished }
  return Done

procedure deleteTodo(id: Todo.id)
  fails: "Failed to delete the to-do."
  only: removes Todo where { id }

  const found = read Todo where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

## The tests

```lang
test "Who deletes a to-do"
  const mia = new User { name: "Mia" }
  const ana = new User { name: "Ana" }
  const dan = new User { name: "Dan" }
  const eva = new User { name: "Eva" }

  save mia
  save ana
  save dan
  save eva

  const design = new Team { owner: mia, name: "Design" }
  save design
  save new TeamMember { team: design, user: ana, role: TeamRole.editor }
  save new TeamMember { team: design, user: dan, role: TeamRole.reader }

  const chores = new TodoList { owner: mia, team: design, name: "Chores" }
  save chores
  const plants = new Todo { inside: chores, title: "Water the plants", finished: false }
  save plants

  expect someone asks deleteTodo(plants.id)
    mia: Done
    ana: Done
    dan: Refused
    eva: NotFound
    visitor: SignedOut

  expect read Todo where { id: plants.id } == Nothing

test "A deleted list takes its to-dos with it"
  given asker: User, chores: TodoList

  const answer = asker asks deleteList(chores.id)

  if (asker.id == chores.owner)
    expect answer == Done
    expect list Todo where { inside: chores.id } == []
  if (asker.id != chores.owner)
    expect answer != Done
    expect read TodoList where { id: chores.id } == chores
```

## Tests on who gets in

```lang
test "Nobody outside a list sees its to-dos"
  given asker: User, chores: TodoList

  const answer = asker asks listTodos(chores.id)

  if (asker.id != chores.owner && !(asker.id in reader(chores.team) || asker.id in editor(chores.team)))
    expect answer == { rows: [], next: Nothing }

test "Only the owner and the editors of a list add to it"
  given asker: User, chores: TodoList, title: Todo.title

  const before = list Todo
  const answer = asker asks addTodo(chores.id, title)

  if (asker.id == chores.owner || asker.id in editor(chores.team))
    expect answer == Worked
    expect every (old of before, old.id != answer.id)
    const made = read Todo where { id: answer.id }
    expect made != Nothing
    expect made pick { inside, title, finished } == { inside: chores.id, title: title, finished: false }

  if (asker.id != chores.owner && !(asker.id in editor(chores.team)))
    expect answer != Worked
    expect list Todo == before
```

## Tests on who deletes and changes

```lang
test "Only the owner and the editors of a list delete its to-dos"
  given asker: User, item: Todo

  const inside = read TodoList where { id: item.inside }
  expect inside != Nothing
  const answer = asker asks deleteTodo(item.id)

  if (asker.id == inside.owner || asker.id in editor(inside.team))
    expect answer == Done
    expect read Todo where { id: item.id } == Nothing
  if (asker.id != inside.owner && !(asker.id in editor(inside.team)))
    expect answer != Done
    expect read Todo where { id: item.id } == item

test "Nobody outside a list changes its to-dos"
  given asker: User, item: Todo, finished: boolean
  const inside = read TodoList where { id: item.inside }
  expect inside != Nothing
  const answer = asker asks finishTodo(item.id, finished)

  if (asker.id == inside.owner || asker.id in editor(inside.team))
    expect answer == Done
    expect read Todo where { id: item.id } == item with { finished: finished }
  if (asker.id != inside.owner && !(asker.id in editor(inside.team)))
    expect answer != Done
    expect read Todo where { id: item.id } == item
```

## What stands out

**The rights on a to-do come from the list it stands in.** `inside.owner` is a person one dot away, and `editor(inside.team)` takes the team of the list for the role. So a to-do stores no team of its own, and one that moves with its list to another team needs no change.

Whoever is only in the old team can't see it from then on. When a team is deleted, its lists and their to-dos stay, with no team. They are their owner's alone then, like any list without one. [One dot](backend.md#who-may-do-what) is as far as a right looks.

**`roleplay test` names two breaks that no test notices:** when everybody may attach to a list, and when everybody may add a to-do. Each alone changes nothing, since whoever adds a to-do needs both rights, and the same people have them.

It isn't online yet. What stands between the program and a browser comes with [piece 11](pieces.md).
