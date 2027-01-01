# A whole domain in one file

Everything about teams stands together: who has which role, the tables with their permissions, what one can ask for, and the tests. Bookmarks aren't in here, although they can belong to a team. Their file takes what it needs from this one.

```lang
// teams

enum TeamRole { reader, editor }

role reader(t: Team.id) from TeamMember where { team: t, role: TeamRole.reader } take user
role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.editor } take user

table Team
  owner: User
  name: text(1 to 100)

  can
    read: owner, reader(id), editor(id)
    attach: owner, editor(id)
    add: owner
    edit(name): owner
    remove: owner

table TeamMember
  team: partOf Team
  user: User
  role: TeamRole
  unique(team, user)

  can
    read: user, team.owner
    add: team.owner
    edit(role): team.owner
    remove: user, team.owner
```

## The procedures

```lang
procedure createTeam(name: Team.name)
  fails: "Failed to create the team."
  only: adds Team

  const made = new Team { owner: me, name }
  save made
  return made pick { id, name }

procedure setRole(team: Team.id, user: User.id, role: TeamRole)
  fails: "Failed to change the role."
  only:
    adds TeamMember where { team, user }
    edits TeamMember where { team, user }

  const found = read TeamMember where { team, user } pick { id }
  if (found == Nothing)
    save new TeamMember { team, user, role }
    return Done

  save found with { role: role }
  return Done

procedure deleteTeam(id: Team.id)
  fails: "Failed to delete the team."
  only: removes Team where { id }

  const found = read Team where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

## Tests on roles

```lang
test "Only the owner of a team gives out roles"
  const cleo = new User { name: "Cleo" }
  save cleo
  const ana = new User { name: "Ana" }
  save ana
  const dan = new User { name: "Dan" }
  save dan

  const design = new Team { owner: cleo.id, name: "Design" }
  save design
  const member = new TeamMember { team: design.id, user: ana.id, role: TeamRole.reader }
  save member

  expect someone asks setRole(design.id, ana.id, TeamRole.editor)
    cleo: Worked
    ana: Refused
    dan: Refused
    visitor: SignedOut

  expect read TeamMember where { team: design.id, user: ana.id } == member with { role: TeamRole.editor }

test "An editor brings nobody in"
  const cleo = new User { name: "Cleo" }
  save cleo
  const ana = new User { name: "Ana" }
  save ana
  const dan = new User { name: "Dan" }
  save dan

  const design = new Team { owner: cleo.id, name: "Design" }
  save design
  save new TeamMember { team: design.id, user: ana.id, role: TeamRole.editor }

  expect someone asks setRole(design.id, dan.id, TeamRole.reader)
    cleo: Worked
    ana: Refused

  const made = read TeamMember where { team: design.id, user: dan.id }
  expect made != Nothing
  expect made.role == TeamRole.reader
```

## Tests on deleting and making a team

```lang
test "A deleted team takes its members with it"
  const cleo = new User { name: "Cleo" }
  save cleo
  const ana = new User { name: "Ana" }
  save ana
  const ben = new User { name: "Ben" }
  save ben
  const dan = new User { name: "Dan" }
  save dan

  const design = new Team { owner: cleo.id, name: "Design" }
  save design
  save new TeamMember { team: design.id, user: ana.id, role: TeamRole.editor }
  save new TeamMember { team: design.id, user: ben.id, role: TeamRole.reader }

  expect someone asks deleteTeam(design.id)
    cleo: Worked
    ana: Refused
    ben: Refused
    dan: NotFound
    visitor: SignedOut

  expect read Team where { id: design.id } == Nothing
  expect count TeamMember where { team: design.id } == 0

test "A new team belongs to whoever makes it"
  const cleo = new User { name: "Cleo" }
  save cleo

  const answer = cleo asks createTeam("Design")

  expect answer.name == "Design"
  const made = read Team where { id: answer.id }
  expect made != Nothing
  expect made pick { owner, name } == { owner: cleo.id, name: "Design" }
```

## Tests about every case

```lang
test "Whoever makes a team owns it"
  given asker: User, name: Team.name

  const before = list Team
  const answer = asker asks createTeam(name)

  expect answer == Worked
  expect every (old of before, old.id != answer.id)
  const made = read Team where { id: answer.id }
  expect made != Nothing
  expect made pick { owner, name } == { owner: asker.id, name }

test "A team's owner gives out any role to anyone"
  given design: Team, person: User, asker: User, newRole: TeamRole

  const answer = asker asks setRole(design.id, person.id, newRole)

  if (asker.id == design.owner)
    expect answer == Done
    const member = read TeamMember where { team: design.id, user: person.id }
    expect member != Nothing
    expect member.role == newRole

test "Nobody else gives out a role, in any team"
  given design: Team, person: User, asker: User, newRole: TeamRole

  const before = list TeamMember
  const answer = asker asks setRole(design.id, person.id, newRole)

  if (asker.id != design.owner)
    expect answer == Refused
    expect list TeamMember == before
```

## Tests on who can delete a team

```lang
test "A team's owner can delete it, and nobody stays behind"
  given design: Team, asker: User

  const answer = asker asks deleteTeam(design.id)

  if (asker.id == design.owner)
    expect answer == Done
    expect read Team where { id: design.id } == Nothing
    expect count TeamMember where { team: design.id } == 0

test "Nobody else deletes a team"
  given design: Team, asker: User

  const before = list Team
  const answer = asker asks deleteTeam(design.id)

  if (asker.id != design.owner)
    expect list Team == before
    if (asker.id in reader(design.id) || asker.id in editor(design.id))
      expect answer == Refused
    if (!(asker.id in reader(design.id) || asker.id in editor(design.id)))
      expect answer == NotFound
```

The table `User` has a file of its own, since every domain uses it. The last five tests are about every case, as [tests.md](tests.md#about-every-case) explains. With the table `User`, all of it stands in `testdata/domain`, and `roleplay test testdata/domain` runs it.

## What the compiler insists on

A file is a whole domain, from the roles down to the tests. None of these is advice: a program that breaks one doesn't compile.

- **Tests stand in the file of what they test.** A test asks only procedures of its own file. A file with tests and neither a procedure nor a function doesn't compile, so there are no files just for tests.

- **Each procedure has a test,** in the same file.

- **Only the file with a table writes to it.** A procedure can use `save`, `saveOnce` and `remove` on the tables that stand in its own file, and on no others. So tables that one procedure saves to or removes from stand in one file. What `partOf` and `optional` change along with it is outside of this. `keepShare` in [shares.md](shares.md#keeping-a-copy) adds a bookmark and its archive, so it stands with both of them in the file with the bookmarks, which begins with `from shares take { Share, receiver, linked }`: the table it reads, and the two roles its own tables name under `can`. A procedure can read tables its file has taken, with their permissions. What a table says about rows that point to it, such as `partOf`, works across files as well.

### Queries, functions and the rows of a test

- **A query and a function by hand don't write at all.** That is their contract. The compiler can't look into them, so for these the rule rests on the person who reads each one, as [backend.md](backend.md#what-is-trusted) says.

- **A test with rows of its own may save them in any table it can name:** those of its file, those it has taken, and `User`. That is before its first request, `expect someone asks` included. Each row still has to fit its table, with its types, `unique`, what it points to and `always`. It is no change the program makes. A test about every case saves nothing, as before.

So one file shows each procedure that writes to a team, and every test of it. It doesn't show all that deleting a team does elsewhere. For that, look for the tables that point to `Team` with `partOf`, whose rows go too, or with `optional`, whose field is set to nothing. A bookmark is one of the second kind.

## Taking something from another file

The file with the bookmarks begins like this:

```lang
// bookmarks

from teams take { Team, reader, editor }

table Bookmark
  owner: User
  team: optional Team
  url: text(1 to 2048)
  title: text(1 to 512)

  can
    read: owner, team.owner, reader(team), editor(team)
    add: owner
    edit(url, title): owner, editor(team)
    edit(team): owner
    remove: owner
```

### What can be taken

- **`from teams take { Team }`** makes the name `Team` from the file `teams` usable in this one. These are the same two words as in a `role`. There `take` has no braces, since it takes the value of one field and not a set of names. The lines stand at the top of a file, one for each file something is taken from.

- **The name of a file is its name without the folder and the ending.** The compiler gets one folder and reads each file of the language in it, also in folders inside. Two files with the same name don't compile, and neither does a `from` with a name no file has. The comment `// teams` above only tells the reader which file it is.

- **Tables, roles, enums, callers and functions can be taken.** A procedure, a query and a test can't. Every procedure is a route, and what two of them share is a function.

  A query is written by hand, and a person has to look at who may see what it gives. That is easier while it is used only beside where it stands.

- **`take` is only about names.** What stands in a file keeps its meaning there. `reader` looks into `TeamMember`, and this file neither has to take that table nor can it name it now. Only the file something stands in can give it away, so nobody takes `Team` from the file with the bookmarks.

### What comes along, and other names

- **What happens to rows doesn't depend on it.** `deleteTeam` sets the field `team` of each bookmark in the team to nothing, although its file never names a bookmark. For this the compiler looks at all tables of the program, as if they stood in one file. The same goes for what a write needs to be all or nothing, for the notes to the screens, and for the permissions.

- **The permissions come along.** They stand on the table, so another file can do no more with it than `can` allows.

- **What isn't taken can't be named.** If a line is missing, or takes something the file doesn't use, the program doesn't compile. So the top of a file always shows what it names from others. Only `User` needs no line, since the language itself knows that table.

- **A colon gives another name.** `from teams take { Group: Team }` takes `Team` and calls it `Group` in this file. As in every pair of braces, the new name stands on the left and what goes into it on the right. In this file only `Group` can be used then. It is still the same table, with the same permissions, and its name in the database stays `Team`. Each thing can be taken once in a file, so `{ Team, Group: Team }` doesn't compile.

### Names that are free

- **A new name has to be free.** It can't be a word of the language, nor the name of something else this file has or takes: a table, role, enum, caller, function, query or procedure. Fields, parameters and names behind `const` don't count, as before: `team: Team` in a table means the field and the table.

- **Two files may take from each other.** A bookmark asks a role from the file with the shares who may read it, and a share points to a bookmark.

  It doesn't matter in which order files are read, or in which order tables, roles, procedures and the like stand in one. The lines inside a procedure or a test go from top to bottom, of course.

  What may not go in a circle still may not: two functions that call each other don't compile, whether they stand in one file or in two.

- **A table, a role, an enum, a caller, a function, a query and a procedure each have a name nobody else has in the whole program,** also in files that take nothing from each other.

  A table's name is its name in the database, and a procedure's is its route. So nothing has to be renamed on the way, but it can be.

The other examples in these docs leave the `from` lines out, as they show only parts of a file.
